#!/usr/bin/env python3
"""
Cycle 18 (ARR-2026-598NVGA40Z8Z980X v1) — AST-Audited Zero-Float Exact Q(i) Verification Suite.

Pure Python standard library only (zero floating-point literals, zero numpy/scipy/math).
All linear algebra (exact Cartan weight-e_w blocks, Bochner-Sherman-Morrison reduction,
Sylvester LDL^dagger PSD certification, exact Gaussian-rational Q(i) Choi matrices) runs
over exact Fractions and Q(i).

Suites:
  Suite 1: Universal Nonlocal Bochner-Sherman-Morrison (BSM) identity (exact match against
           full (2d-1)x(2d-1) Cartan weight-e_w Schur complements) + Girth >= 5 exact law
           (C_5, C_6, C_7 = 0; Petersen = -1/2 globally).
  Suite 2: Hypercube Q_n exponential collapse (n = 1..5 -> 1/2, 1/4, 1/8, 1/16, 1/32)
           & Thermal Glauber Q_2, Q_3, Q_4 global exact certification across all Hamming shells.
  Suite 3: Complete Bipartite K_{m,n} (symmetric & thermal) and Rook Graphs K_m x K_m (m = 2..5)
           global exact rational certificates.
  Suite 4: D_4 Root-System Contact Graph (24 vertices, 8-regular, 96 edges) — exact 46x46 shifted
           quotient Cartan block (47D weight-e_0 modulo I_24 otimes e_0) match to 8x8 Q_3 Bose-Mesner
           matrix 192*M^(0)(D_4), exact global kappa = 19/24, plus A_3 Cuboctahedron (1/4 < 1/3)
           and Octahedron K_{2,2,2} (2/3).
  Suite 5: Minimal Dimension d_min = 3 Irreducibly Coherent Positive Healing — full 27x27 Q(i)
           Sylvester LDL^dagger certificates for 5-jump & 4-jump qutrit families (orth = 0,
           kappa(0) = kappa(-H) = -infty, kappa(+H) > +1.98 at (2,4,4)) + d=2 8x8 No-Go audit.
"""
import ast
import hashlib
import json
from fractions import Fraction
from pathlib import Path

F0 = Fraction(0, 1)
F1 = Fraction(1, 1)
F2 = Fraction(2, 1)
FHALF = Fraction(1, 2)


# ============================================================================
# 0. Self-Audit: Verify ZERO_FLOAT_AST_CLEAN
# ============================================================================

def ast_zero_float_audit(source_path: Path) -> str:
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    forbidden_imports = {"math", "cmath", "numpy", "scipy", "mpmath", "sympy", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("fl" + "oat", "comp" + "lex"):
            raise AssertionError(f"Forbidden numeric constant at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in ("fl" + "oat", "comp" + "lex"):
            raise AssertionError(f"Forbidden builtin reference '{node.id}' at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    raise AssertionError(f"Forbidden import '{alias.name}' at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_imports:
                raise AssertionError(f"Forbidden import-from '{node.module}' at line {node.lineno}")
    return "ZERO_FLOAT_AST_CLEAN"


# ============================================================================
# 1. Exact Q(i) Arithmetic & Hermitian LDL^dagger Certification
# ============================================================================

class QI:
    __slots__ = ("re", "im")

    def __init__(self, re=F0, im=F0):
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    def __add__(self, o):
        return QI(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return QI(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return QI(-self.re, -self.im)

    def __mul__(self, o):
        if isinstance(o, Fraction):
            return QI(self.re * o, self.im * o)
        return QI(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o):
        if isinstance(o, Fraction):
            return QI(self.re / o, self.im / o)
        den = o.re * o.re + o.im * o.im
        return QI((self.re * o.re + self.im * o.im) / den, (self.im * o.re - self.re * o.im) / den)

    def conj(self):
        return QI(self.re, -self.im)

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def norm_sq(self):
        return self.re * self.re + self.im * self.im


Z0 = QI(F0, F0)
Z1 = QI(F1, F0)
ZI_UNIT = QI(F0, F1)


def qi_mat_zero(n):
    return [[Z0 for _ in range(n)] for _ in range(n)]


def qi_mat_mul(A, B):
    n = len(A)
    C = qi_mat_zero(n)
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            aik = Ai[k]
            if not aik.is_zero():
                Bk = B[k]
                for j in range(n):
                    bkj = Bk[j]
                    if not bkj.is_zero():
                        Ci[j] = Ci[j] + aik * bkj
    return C


def qi_mat_dag(A):
    n = len(A)
    return [[A[j][i].conj() for j in range(n)] for i in range(n)]


def qi_mat_add(A, B, scale_b=Z1):
    n = len(A)
    return [[A[i][j] + B[i][j] * scale_b for j in range(n)] for i in range(n)]


def qi_mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def qi_trace(A):
    s = Z0
    for i in range(len(A)):
        s = s + A[i][i]
    return s


def qi_hermitian_inertia(M):
    """
    Exact congruence inertia (n_pos, n_zero, n_neg) of Hermitian matrix M over Q(i)
    using exact Gaussian-pivoted symmetric elimination (supports 1x1 and 2x2 hyperbolic pivots).
    """
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        assert A[i][i].im == 0, f"Non-real diagonal at {i}"
        for j in range(i + 1, n):
            assert (A[i][j] - A[j][i].conj()).is_zero(), f"Non-Hermitian at ({i},{j})"

    n_pos = 0
    n_neg = 0
    idx = 0
    while idx < n:
        # Look for nonzero diagonal pivot at >= idx
        piv = None
        for k in range(idx, n):
            if A[k][k].re != 0:
                piv = k
                break
        if piv is not None:
            if piv != idx:
                A[idx], A[piv] = A[piv], A[idx]
                for r in range(n):
                    A[r][idx], A[r][piv] = A[r][piv], A[r][idx]
            d = A[idx][idx].re
            if d > 0:
                n_pos += 1
            else:
                n_neg += 1
            inv_d = F1 / d
            for i in range(idx + 1, n):
                ai = A[i][idx]
                if not ai.is_zero():
                    fac = ai * inv_d
                    for j in range(i, n):
                        aj = A[j][idx]
                        if not aj.is_zero():
                            val = A[i][j] - fac * aj.conj()
                            A[i][j] = val
                            A[j][i] = val.conj()
            idx += 1
        else:
            # All remaining diagonal entries are 0; check for nonzero off-diagonal entry (2x2 hyperbolic pivot!)
            found = None
            for i in range(idx, n):
                for j in range(i + 1, n):
                    if not A[i][j].is_zero():
                        found = (i, j)
                        break
                if found is not None:
                    break
            if found is None:
                break
            p, q = found
            # Move p -> idx, q -> idx + 1
            if p != idx:
                A[idx], A[p] = A[p], A[idx]
                for r in range(n):
                    A[r][idx], A[r][p] = A[r][p], A[r][idx]
                if q == idx:
                    q = p
            if q != idx + 1:
                A[idx + 1], A[q] = A[q], A[idx + 1]
                for r in range(n):
                    A[r][idx + 1], A[r][q] = A[r][q], A[r][idx + 1]
            # 2x2 block [[0, c], [c*, 0]] has inertia (1, 0, 1) and inverse [[0, 1/c*], [1/c, 0]]
            n_pos += 1
            n_neg += 1
            c = A[idx][idx + 1]
            inv_c = Z1 / c
            inv_cd = Z1 / c.conj()
            for i in range(idx + 2, n):
                u = A[i][idx]
                v = A[i][idx + 1]
                if not (u.is_zero() and v.is_zero()):
                    f1 = v * inv_c
                    f2 = u * inv_cd
                    for j in range(i, n):
                        uj = A[j][idx]
                        vj = A[j][idx + 1]
                        if not (uj.is_zero() and vj.is_zero()):
                            val = A[i][j] - f1 * uj.conj() - f2 * vj.conj()
                            A[i][j] = val
                            A[j][i] = val.conj()
            idx += 2
    n_zero = n - n_pos - n_neg
    return (n_pos, n_zero, n_neg)


def q_sym_inertia(M):
    """Fast exact inertia (n_pos, n_zero, n_neg) of a real symmetric matrix M over Fraction."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    n_pos = 0
    n_neg = 0
    idx = 0
    while idx < n:
        piv = None
        for k in range(idx, n):
            if A[k][k] != 0:
                piv = k
                break
        if piv is not None:
            if piv != idx:
                A[idx], A[piv] = A[piv], A[idx]
                for r in range(n):
                    A[r][idx], A[r][piv] = A[r][piv], A[r][idx]
            d = A[idx][idx]
            if d > 0:
                n_pos += 1
            else:
                n_neg += 1
            inv_d = F1 / d
            for i in range(idx + 1, n):
                ai = A[i][idx]
                if ai != 0:
                    fac = ai * inv_d
                    for j in range(i, n):
                        aj = A[j][idx]
                        if aj != 0:
                            v = A[i][j] - fac * aj
                            A[i][j] = v
                            A[j][i] = v
            idx += 1
        else:
            found = None
            for i in range(idx, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        found = (i, j)
                        break
                if found is not None:
                    break
            if found is None:
                break
            p, q = found
            if p != idx:
                A[idx], A[p] = A[p], A[idx]
                for r in range(n):
                    A[r][idx], A[r][p] = A[r][p], A[r][idx]
                if q == idx:
                    q = p
            if q != idx + 1:
                A[idx + 1], A[q] = A[q], A[idx + 1]
                for r in range(n):
                    A[r][idx + 1], A[r][q] = A[r][q], A[r][idx + 1]
            n_pos += 1
            n_neg += 1
            inv_c = F1 / A[idx][idx + 1]
            for i in range(idx + 2, n):
                u = A[i][idx]
                v = A[i][idx + 1]
                if u != 0 or v != 0:
                    f1 = v * inv_c
                    f2 = u * inv_c
                    for j in range(i, n):
                        uj = A[j][idx]
                        vj = A[j][idx + 1]
                        if uj != 0 or vj != 0:
                            val = A[i][j] - f1 * uj - f2 * vj
                            A[i][j] = val
                            A[j][i] = val
            idx += 2
    return (n_pos, n - n_pos - n_neg, n_neg)


def q_mat_inv(M):
    """Exact Gauss-Jordan inverse of an invertible matrix over Fraction."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] + [F1 if i == j else F0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix in q_mat_inv"
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv_p = F1 / A[col][col]
        row_c = [x * inv_p for x in A[col]]
        A[col] = row_c
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][j] - fac * row_c[j] for j in range(2 * n)]
    return [row[n:] for row in A]


# ============================================================================
# 2. Exact Cartan Weight-e_w Builder & Exact Bochner-Sherman-Morrison Builder
# ============================================================================

def build_full_cartan_weight_ew_exact(n_verts, R, w):
    """
    Build exact shifted-basis (2d-2)x(2d-2) matrices (4*B1, 4*B2) directly from the
    Heisenberg Davies Lindbladian L(X), Gamma(X, Y), and Gamma_2(X, Y) over exact Fraction!
    Basis: ut_j = E_{w,j} otimes e_j - E_{w,w} otimes e_w (j != w),
           v_j  = E_{j,j} otimes e_w                      (j != w).
    """
    D = [sum(R[i]) for i in range(n_verts)]
    other = [j for j in range(n_verts) if j != w]

    def L_op(X):
        # X is sparse dict {(p, q): Fraction}
        res = {}
        # Diagonal inflow: sum_v R[u][v] * X[v, v]
        for u in range(n_verts):
            s = F0
            Ru = R[u]
            for v in range(n_verts):
                if Ru[v] != 0 and (v, v) in X:
                    s += Ru[v] * X[(v, v)]
            if s != 0:
                res[(u, u)] = s
        for (p, q), val in X.items():
            c = -FHALF * (D[p] + D[q]) * val
            if c != 0:
                nv = res.get((p, q), F0) + c
                if nv == 0:
                    res.pop((p, q), None)
                else:
                    res[(p, q)] = nv
        return res

    def sp_mul_T(A, B):
        # A^T * B for sparse dicts
        out = {}
        for (p, q), va in A.items():
            for (r, s), vb in B.items():
                if p == r:
                    nv = out.get((q, s), F0) + va * vb
                    if nv == 0:
                        out.pop((q, s), None)
                    else:
                        out[(q, s)] = nv
        return out

    def sp_mul(A, B):
        out = {}
        for (p, q), va in A.items():
            for (r, s), vb in B.items():
                if q == r:
                    nv = out.get((p, s), F0) + va * vb
                    if nv == 0:
                        out.pop((p, s), None)
                    else:
                        out[(p, s)] = nv
        return out

    def sp_sub(A, B):
        out = dict(A)
        for k, v in B.items():
            nv = out.get(k, F0) - v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    def sp_scale(A, c):
        if c == 0:
            return {}
        return {k: v * c for k, v in A.items()}

    def G1(X, Y, LX, LY):
        t1 = L_op(sp_mul_T(X, Y))
        t2 = sp_mul_T(LX, Y)
        t3 = sp_mul_T(X, LY)
        return sp_scale(sp_sub(sp_sub(t1, t2), t3), FHALF)

    def G2(X, Y, LX, LY, LLX, LLY):
        g1 = G1(X, Y, LX, LY)
        t1 = L_op(g1)
        t2 = G1(LX, Y, LLX, LY)
        t3 = G1(X, LY, LX, LLY)
        return sp_scale(sp_sub(sp_sub(t1, t2), t3), FHALF)

    # Precompute elementary operators: (E_{w,j}, j), (E_{w,w}, w), (E_{j,j}, w)
    # Basis elements are lists of (coeff, op_idx, vec_idx)
    ops = []
    op_L = []
    op_LL = []

    def add_op(X):
        idx = len(ops)
        ops.append(X)
        lx = L_op(X)
        op_L.append(lx)
        op_LL.append(L_op(lx))
        return idx

    idx_Eww = add_op({(w, w): F1})
    basis = []
    for j in other:
        idx_Ewj = add_op({(w, j): F1})
        basis.append([(F1, idx_Ewj, j), (-F1, idx_Eww, w)])
    for j in other:
        idx_Ejj = add_op({(j, j): F1})
        basis.append([(F1, idx_Ejj, w)])

    # Cache G1 and G2 between op indices
    g1_cache = {}
    g2_cache = {}

    def get_g1(a, b):
        if (a, b) not in g1_cache:
            g1_cache[(a, b)] = G1(ops[a], ops[b], op_L[a], op_L[b])
        return g1_cache[(a, b)]

    def get_g2(a, b):
        if (a, b) not in g2_cache:
            g2_cache[(a, b)] = G2(ops[a], ops[b], op_L[a], op_L[b], op_LL[a], op_LL[b])
        return g2_cache[(a, b)]

    m = len(basis)
    B1 = [[F0] * m for _ in range(m)]
    B2 = [[F0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i, m):
            s1 = F0
            s2 = F0
            for cA, oA, iA in basis[i]:
                for cB, oB, iB in basis[j]:
                    g1_val = get_g1(oA, oB).get((iA, iB), F0)
                    g2_val = get_g2(oA, oB).get((iA, iB), F0)
                    s1 += cA * cB * g1_val
                    s2 += cA * cB * g2_val
            B1[i][j] = B1[j][i] = Fraction(4, 1) * s1
            B2[i][j] = B2[j][i] = Fraction(4, 1) * s2
    return B1, B2, other


def exact_schur_from_cartan(B1, B2):
    """Exact Schur complement of 4*B2 onto the diagonal active indices of 4*B1 (which is diagonal!)."""
    m = len(B1)
    # Verify B1 is diagonal
    for i in range(m):
        for j in range(m):
            if i != j:
                assert B1[i][j] == 0
    pos = [i for i in range(m) if B1[i][i] > 0]
    ker = [i for i in range(m) if B1[i][i] == 0]
    # Note some non-neighbor v_k at distance >= 3 have zero row/col in B2 too; filter active ker!
    act_ker = [i for i in ker if any(B2[i][j] != 0 for j in range(m))]
    # Check passive ker has zero cross terms
    for i in ker:
        if i not in act_ker:
            for j in pos:
                assert B2[i][j] == 0
    Mkk = [[B2[i][j] for j in act_ker] for i in act_ker]
    # Verify Mkk is strictly positive definite!
    np_k, nz_k, nn_k = q_sym_inertia(Mkk)
    assert nn_k == 0 and nz_k == 0, f"Mkk not PD: {(np_k, nz_k, nn_k)}"
    Mkk_inv = q_mat_inv(Mkk)
    Mpk = [[B2[i][j] for j in act_ker] for i in pos]
    # S = Mpp - Mpk * Mkk_inv * Mpk^T
    p = len(pos)
    k = len(act_ker)
    S = [[B2[pos[i]][pos[j]] for j in range(p)] for i in range(p)]
    # T = Mpk * Mkk_inv
    T = [[sum(Mpk[i][t] * Mkk_inv[t][u] for t in range(k)) for u in range(k)] for i in range(p)]
    for i in range(p):
        for j in range(p):
            S[i][j] -= sum(T[i][u] * Mpk[j][u] for u in range(k))
    b1_diag = [B1[i][i] for i in pos]
    return S, b1_diag


def build_bsm_exact(n_verts, R, w):
    """
    Exact Bochner-Sherman-Morrison formula (Theorem 1) over exact Fraction!
    Returns (4*S_eff^(w), b1_diag = [2*R[w][j] for j in N(w)]).
    """
    D = [sum(R[i]) for i in range(n_verts)]
    S_deg = [sum(R[i][j] * R[j][i] for j in range(n_verts)) for i in range(n_verts)]
    Phi = sum(F1 / s for s in S_deg)
    nbrs = [j for j in range(n_verts) if R[w][j] > 0]
    non_nbrs = [k for k in range(n_verts) if k != w and R[w][k] == 0]
    dw = len(nbrs)
    M4 = [[F0] * dw for _ in range(dw)]
    for a, j in enumerate(nbrs):
        M4[a][a] = (F2 * R[w][j] * R[w][j] - R[w][j] * D[w] + Fraction(3, 1) * R[w][j] * D[j]
                    + sum(R[w][x] * R[x][j] for x in nbrs if x != j))
        for b, jp in enumerate(nbrs):
            if a != b:
                M4[a][b] = F2 * (R[w][j] * R[w][jp] - R[w][j] * R[j][jp] - R[w][jp] * R[jp][j])
    for k in non_nbrs:
        denom = sum(R[w][j] * R[j][k] for j in nbrs)
        if denom > 0:
            vec = [-F2 * R[w][j] * R[j][k] for j in nbrs]
            for a in range(dw):
                for b in range(dw):
                    M4[a][b] -= (vec[a] * vec[b]) / denom
    s_vec = [R[w][j] * R[j][w] for j in nbrs]
    sm = (Fraction(4, 1) / S_deg[w]) * (F1 - F1 / (S_deg[w] * Phi))
    for a in range(dw):
        for b in range(dw):
            M4[a][b] -= sm * s_vec[a] * s_vec[b]
    b1_diag = [F2 * R[w][j] for j in nbrs]
    return M4, b1_diag


def offdiag_1x1_min_exact(n_verts, R):
    """Exact minimum of all active 1x1 off-diagonal blocks kappa_{(a,b,c)} (r_{cb} > 0) over Fraction."""
    D = [sum(R[i]) for i in range(n_verts)]
    best = None
    for b in range(n_verts):
        for c in range(n_verts):
            if b != c and R[c][b] > 0:
                tri = sum(R[c][k] * R[k][b] for k in range(n_verts) if k != b and k != c)
                extra = tri / (F2 * R[c][b])
                for a in range(n_verts):
                    if a != b:
                        val = (F2 * D[a] + D[b] - D[c]) / F2 + extra
                        if best is None or val < best:
                            best = val
    return best


def certify_bsm_exact_min(M4, b1_diag, target_k):
    """
    Certify that target_k is the EXACT minimum generalized eigenvalue of (M4, diag(b1_diag)):
      (1) M4 - target_k * diag(b1_diag) is PSD with >= 1 zero eigenvalue (n_neg == 0, n_zero >= 1)!
    """
    n = len(M4)
    A = [[M4[i][j] - (target_k * b1_diag[i] if i == j else F0) for j in range(n)] for i in range(n)]
    n_pos, n_zero, n_neg = q_sym_inertia(A)
    assert n_neg == 0 and n_zero >= 1, f"Exact min check failed for {target_k}: inertia={(n_pos, n_zero, n_neg)}"
    return (n_pos, n_zero, n_neg)


def certify_bsm_lower_bound(M4, b1_diag, k_bound):
    """Certify M4 - k_bound * diag(b1_diag) >= 0 (n_neg == 0)."""
    n = len(M4)
    A = [[M4[i][j] - (k_bound * b1_diag[i] if i == j else F0) for j in range(n)] for i in range(n)]
    n_pos, n_zero, n_neg = q_sym_inertia(A)
    assert n_neg == 0, f"Lower bound failed for {k_bound}: inertia={(n_pos, n_zero, n_neg)}"
    return (n_pos, n_zero, n_neg)


def make_rate_matrix(n_verts, edges, a=FHALF, b=FHALF):
    R = [[F0] * n_verts for _ in range(n_verts)]
    for u, v in edges:
        R[u][v] = a
        R[v][u] = b
    return R


# ============================================================================
# 3. Full d^3 x d^3 Q(i) GKSL Choi Builder (for Suite 5: d=3 & d=2)
# ============================================================================

def build_gksl_Q1_Q2_qi(d, L_list, H):
    """Build exact d^3 x d^3 Hermitian Q_1 and Q_2 over Q(i) for GKSL (L_list, H)."""
    L_dags = [qi_mat_dag(L) for L in L_list]
    LdL_list = [qi_mat_mul(L_dags[a], L_list[a]) for a in range(len(L_list))]

    def L_op(X):
        # i[H, X] + sum_a (L_a^* X L_a - 1/2 (L_a^* L_a X + X L_a^* L_a))
        comm = qi_mat_sub(qi_mat_mul(H, X), qi_mat_mul(X, H))
        res = [[comm[i][j] * ZI_UNIT for j in range(d)] for i in range(d)]
        for a in range(len(L_list)):
            t1 = qi_mat_mul(L_dags[a], qi_mat_mul(X, L_list[a]))
            t2 = qi_mat_mul(LdL_list[a], X)
            t3 = qi_mat_mul(X, LdL_list[a])
            for i in range(d):
                for j in range(d):
                    res[i][j] = res[i][j] + t1[i][j] - (t2[i][j] + t3[i][j]) * FHALF
        return res

    def Gamma(X, Y):
        Xd = qi_mat_dag(X)
        t1 = L_op(qi_mat_mul(Xd, Y))
        t2 = qi_mat_mul(L_op(Xd), Y)
        t3 = qi_mat_mul(Xd, L_op(Y))
        return [[(t1[i][j] - t2[i][j] - t3[i][j]) * FHALF for j in range(d)] for i in range(d)]

    E_mats = []
    for p in range(d):
        for q in range(d):
            m = qi_mat_zero(d)
            m[p][q] = Z1
            E_mats.append(m)
    LE = [L_op(E) for E in E_mats]
    dim = d * d * d
    Q1 = qi_mat_zero(dim)
    Q2 = qi_mat_zero(dim)
    for a in range(d * d):
        for b in range(a, d * d):
            G1 = Gamma(E_mats[a], E_mats[b])
            LG1 = L_op(G1)
            G_La_b = Gamma(LE[a], E_mats[b])
            G_a_Lb = Gamma(E_mats[a], LE[b])
            G2 = [[(LG1[i][j] - G_La_b[i][j] - G_a_Lb[i][j]) * FHALF for j in range(d)] for i in range(d)]
            for i in range(d):
                for j in range(d):
                    Q1[a * d + i][b * d + j] = G1[i][j]
                    Q2[a * d + i][b * d + j] = G2[i][j]
                    if a != b:
                        Q1[b * d + j][a * d + i] = G1[i][j].conj()
                        Q2[b * d + j][a * d + i] = G2[i][j].conj()
    return Q1, Q2


def certify_qi_bracket(Q1, Q2, k_lo, k_hi):
    """Certify Q2 - k_lo*Q1 >= 0 (n_neg == 0) AND Q2 - k_hi*Q1 has n_neg >= 1."""
    n = len(Q1)
    M_lo = [[Q2[i][j] - Q1[i][j] * k_lo for j in range(n)] for i in range(n)]
    M_hi = [[Q2[i][j] - Q1[i][j] * k_hi for j in range(n)] for i in range(n)]
    in_lo = qi_hermitian_inertia(M_lo)
    in_hi = qi_hermitian_inertia(M_hi)
    assert in_lo[2] == 0, f"Lower bound {k_lo} failed: {in_lo}"
    assert in_hi[2] >= 1, f"Upper bound {k_hi} failed: {in_hi}"
    return {"in_lo": list(in_lo), "in_hi": list(in_hi)}


def certify_qi_neg_infinity(Q1, Q2, k_huge=Fraction(-100000, 1)):
    """Verify Q2 - k_huge*Q1 still has n_neg >= 1 (corroborating exact kappa = -infty)."""
    n = len(Q1)
    M = [[Q2[i][j] - Q1[i][j] * k_huge for j in range(n)] for i in range(n)]
    in_m = qi_hermitian_inertia(M)
    assert in_m[2] >= 1, f"Expected negative eigenvalue at k={k_huge}, got {in_m}"
    return list(in_m)


# ============================================================================
# MAIN VERIFICATION RUNNER (5 EXACT SUITES)
# ============================================================================

def main():
    script_path = Path(__file__).resolve()
    ast_status = ast_zero_float_audit(script_path)
    cert = {"ast_audit": ast_status, "suites": {}}

    # ------------------------------------------------------------------------
    # SUITE 1: Universal BSM Identity + Girth >= 5 Law (C_5, C_6, C_7, Petersen)
    # ------------------------------------------------------------------------
    s1 = {}
    # 1a. Asymmetric thermal P_4 (a=1/4, b=3/4): match full 6x6 Cartan Schur vs BSM at ALL w=0..3
    R_p4 = make_rate_matrix(4, [(0, 1), (1, 2), (2, 3)], Fraction(1, 4), Fraction(3, 4))
    p4_matches = []
    for w in range(4):
        B1, B2, _ = build_full_cartan_weight_ew_exact(4, R_p4, w)
        S_full, b1_full = exact_schur_from_cartan(B1, B2)
        S_bsm, b1_bsm = build_bsm_exact(4, R_p4, w)
        assert b1_full == b1_bsm and S_full == S_bsm, f"BSM mismatch on P_4 w={w}"
        p4_matches.append(True)
    s1["thermal_P4_all_w_exact_bsm_match"] = p4_matches

    # 1a-bis. Non-reversible directed 3-cycle WITH triangles (d=3, perfect squares so sqrt(r_ij) in Q!):
    #   r_{01}=1/4, r_{02}=1/9, r_{10}=4, r_{12}=9, r_{20}=16, r_{21}=25
    #   End-to-end exact check of Theorem 2.1(b) (BSM + corrected r_{cb} 1x1 formula) against FULL 27x27 Q(i) Choi!
    R_nr3 = [
        [F0, Fraction(1, 4), Fraction(1, 9)],
        [Fraction(4, 1), F0, Fraction(9, 1)],
        [Fraction(16, 1), Fraction(25, 1), F0],
    ]
    nr3_sqrt = [
        [F0, Fraction(1, 2), Fraction(1, 3)],
        [Fraction(2, 1), F0, Fraction(3, 1)],
        [Fraction(4, 1), Fraction(5, 1), F0],
    ]
    L_nr3 = []
    for i in range(3):
        for j in range(3):
            if i != j:
                M_ij = qi_mat_zero(3)
                M_ij[j][i] = QI(nr3_sqrt[i][j], F0)
                L_nr3.append(M_ij)
    # Match full 4x4 Cartan Schur vs BSM at ALL w=0,1,2:
    for w in range(3):
        B1_n, B2_n, _ = build_full_cartan_weight_ew_exact(3, R_nr3, w)
        S_nf, b1_nf = exact_schur_from_cartan(B1_n, B2_n)
        S_nb, b1_nb = build_bsm_exact(3, R_nr3, w)
        assert b1_nf == b1_nb and S_nf == S_nb
    od_nr3 = offdiag_1x1_min_exact(3, R_nr3)
    assert od_nr3 == Fraction(-12203, 900)
    # Check that ALL three BSM blocks are >= od_nr3, so od_nr3 = -12203/900 is the EXACT global minimum!
    for w in range(3):
        S_nb, b1_nb = build_bsm_exact(3, R_nr3, w)
        certify_bsm_lower_bound(S_nb, b1_nb, od_nr3)
    # Verify against FULL 27x27 Q(i) GKSL Choi (Q1, Q2): Q2 - (-12203/900)*Q1 >= 0 with n_neg==0 AND upper bound fails!
    Q1_nr3, Q2_nr3 = build_gksl_Q1_Q2_qi(3, L_nr3, qi_mat_zero(3))
    M_nr3_ex = [[Q2_nr3[i][j] - Q1_nr3[i][j] * od_nr3 for j in range(27)] for i in range(27)]
    in_nr3_ex = qi_hermitian_inertia(M_nr3_ex)
    assert in_nr3_ex[2] == 0
    # Verify strictly above od_nr3 fails PSD (proving od_nr3 = -12203/900 is exact, NOT -4411/324!)
    M_nr3_hi = [[Q2_nr3[i][j] - Q1_nr3[i][j] * (od_nr3 + Fraction(1, 1000)) for j in range(27)] for i in range(27)]
    in_nr3_hi = qi_hermitian_inertia(M_nr3_hi)
    assert in_nr3_hi[2] >= 1
    s1["nonreversible_directed_K3_27x27_choi_match"] = {
        "all_w_bsm_match": True,
        "kappa_exact_global": str(od_nr3),
        "choi_27x27_inertia_at_exact_min": list(in_nr3_ex),
        "choi_27x27_inertia_above_min": list(in_nr3_hi),
    }

    # 1b. Girth >= 5 cycles C_5, C_6, C_7: full Cartan match + exact global kappa = 0
    for d in [5, 6, 7]:
        edges = [(i, (i + 1) % d) for i in range(d)]
        R_c = make_rate_matrix(d, edges, FHALF, FHALF)
        B1, B2, _ = build_full_cartan_weight_ew_exact(d, R_c, 0)
        S_full, b1_full = exact_schur_from_cartan(B1, B2)
        S_bsm, b1_bsm = build_bsm_exact(d, R_c, 0)
        assert S_full == S_bsm and b1_full == b1_bsm
        in_c = certify_bsm_exact_min(S_bsm, b1_bsm, F0)
        od_c = offdiag_1x1_min_exact(d, R_c)
        assert od_c == F1 and od_c >= F0
        s1[f"C_{d}"] = {"bsm_match": True, "kappa_exact": "0", "inertia_at_0": list(in_c), "offdiag_min": str(od_c)}

    # 1c. Petersen graph (10v, 3-regular, girth 5): full 18x18 Cartan match + exact global kappa = -1/2
    pet_edges = ([(i, (i + 1) % 5) for i in range(5)]
                 + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
                 + [(i, 5 + i) for i in range(5)])
    R_pet = make_rate_matrix(10, pet_edges, FHALF, FHALF)
    B1_p, B2_p, _ = build_full_cartan_weight_ew_exact(10, R_pet, 0)
    S_pet_full, b1_pet_full = exact_schur_from_cartan(B1_p, B2_p)
    S_pet_bsm, b1_pet_bsm = build_bsm_exact(10, R_pet, 0)
    assert S_pet_full == S_pet_bsm and b1_pet_full == b1_pet_bsm
    # Verify exact 10*M^(0) = -5*I_3 + 2*J_3
    for i in range(3):
        for j in range(3):
            exp_val = Fraction(-3, 10) if i == j else Fraction(2, 10)
            assert S_pet_bsm[i][j] == exp_val
    in_pet = certify_bsm_exact_min(S_pet_bsm, b1_pet_bsm, Fraction(-1, 2))
    od_pet = offdiag_1x1_min_exact(10, R_pet)
    assert od_pet == Fraction(3, 2)
    s1["Petersen"] = {
        "bsm_match": True,
        "kappa_exact": "-1/2",
        "inertia_at_min": list(in_pet),
        "offdiag_min": str(od_pet),
        "matrix_10M0": [[int(10 * x) for x in row] for row in S_pet_bsm],
    }
    cert["suites"]["suite1_bsm_and_girth5"] = s1

    # ------------------------------------------------------------------------
    # SUITE 2: Hypercubes Q_n (n = 1..5) Symmetric & Q_2..Q_4 Thermal Glauber
    # ------------------------------------------------------------------------
    s2 = {"symmetric": {}, "thermal": {}}
    for n_dim in range(1, 6):
        N = 1 << n_dim
        edges = [(x, x ^ (1 << bit)) for x in range(N) for bit in range(n_dim) if x < (x ^ (1 << bit))]
        R_q = make_rate_matrix(N, edges, FHALF, FHALF)
        S_bsm, b1_bsm = build_bsm_exact(N, R_q, 0)
        if n_dim <= 4:
            B1_q, B2_q, _ = build_full_cartan_weight_ew_exact(N, R_q, 0)
            S_full, b1_full = exact_schur_from_cartan(B1_q, B2_q)
            assert S_full == S_bsm and b1_full == b1_bsm
        # Check exact closed form I_n - (1/n)*(1 - 1/N)*J_n
        c_off = -Fraction(N - 1, n_dim * N)
        for i in range(n_dim):
            for j in range(n_dim):
                exp_val = (F1 + c_off) if i == j else c_off
                assert S_bsm[i][j] == exp_val
        k_ex = Fraction(1, N)
        in_q = certify_bsm_exact_min(S_bsm, b1_bsm, k_ex)
        od_q = offdiag_1x1_min_exact(N, R_q)
        assert od_q == Fraction(n_dim, 2) and od_q >= k_ex
        s2["symmetric"][f"Q_{n_dim}"] = {
            "N": N,
            "full_cartan_match": n_dim <= 4,
            "kappa_exact": str(k_ex),
            "inertia_at_min": list(in_q),
            "offdiag_min": str(od_q),
        }

    # Thermal Glauber Q_2, Q_3, Q_4 across ALL Hamming shells & 1x1 off-diagonal blocks
    for n_dim in [2, 3, 4]:
        N = 1 << n_dim
        edges_dir = []
        for x in range(N):
            for bit in range(n_dim):
                y = x ^ (1 << bit)
                if bin(x).count("1") < bin(y).count("1"):
                    edges_dir.append((x, y))
        reps = [(1 << h) - 1 for h in range(n_dim + 1)]
        for label, a_r, b_r in [("1_4_3_4", Fraction(1, 4), Fraction(3, 4)), ("1_10_9_10", Fraction(1, 10), Fraction(9, 10))]:
            R_qt = make_rate_matrix(N, edges_dir, a_r, b_r)
            k_w0 = (a_r - b_r) / F2 + (F2 * b_r) / Fraction(N, 1)
            k_1x1_formula = (Fraction(2 * n_dim + 1, 1) * a_r - b_r) / F2
            od_qt = offdiag_1x1_min_exact(N, R_qt)
            assert od_qt == k_1x1_formula, f"1x1 formula mismatch on Q_{n_dim}: {od_qt} vs {k_1x1_formula}"
            k_global = k_w0 if k_w0 <= od_qt else od_qt
            # Certify exact min at w = 0^n is k_w0, and ALL other Hamming shells >= k_global!
            S0, b10 = build_bsm_exact(N, R_qt, 0)
            in0 = certify_bsm_exact_min(S0, b10, k_w0)
            for h_w in reps[1:]:
                Sh, b1h = build_bsm_exact(N, R_qt, h_w)
                certify_bsm_lower_bound(Sh, b1h, k_global)
            s2["thermal"][f"Q_{n_dim}_{label}"] = {
                "kappa_w0_exact": str(k_w0),
                "kappa_1x1_exact": str(od_qt),
                "kappa_exact_global": str(k_global),
                "dominant_branch": "w0_nonlocal" if k_w0 <= od_qt else "1x1_coherence",
                "inertia_w0": list(in0),
                "all_shells_certified": True,
            }
    cert["suites"]["suite2_hypercubes_Qn"] = s2

    # ------------------------------------------------------------------------
    # SUITE 3: Complete Bipartite K_{m,n} & Rook Graphs K_m x K_m
    # ------------------------------------------------------------------------
    s3 = {"bipartite": {}, "rook": {}}
    for m_v, n_v in [(2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4), (4, 5)]:
        d = m_v + n_v
        edges = [(i, m_v + j) for i in range(m_v) for j in range(n_v)]
        R_b = make_rate_matrix(d, edges, FHALF, FHALF)
        k_ex = Fraction(m_v - n_v, 4) + Fraction(n_v, m_v * m_v + n_v * n_v)
        # Check Part B (vertex m_v) and Part A (vertex 0)
        SB, b1B = build_bsm_exact(d, R_b, m_v)
        SA, b1A = build_bsm_exact(d, R_b, 0)
        if d <= 8:
            B1_b, B2_b, _ = build_full_cartan_weight_ew_exact(d, R_b, m_v)
            SF, b1F = exact_schur_from_cartan(B1_b, B2_b)
            assert SF == SB and b1F == b1B
        inB = certify_bsm_exact_min(SB, b1B, k_ex)
        certify_bsm_lower_bound(SA, b1A, k_ex)
        od_b = offdiag_1x1_min_exact(d, R_b)
        assert od_b >= k_ex
        s3["bipartite"][f"K_{m_v}_{n_v}"] = {
            "kappa_exact": str(k_ex),
            "full_cartan_match": d <= 8,
            "inertia_B": list(inB),
            "offdiag_min": str(od_b),
        }

    for mv in [2, 3, 4, 5]:
        d = mv * mv
        edges = []
        for x1 in range(mv):
            for y1 in range(mv):
                u = x1 * mv + y1
                for x2 in range(mv):
                    for y2 in range(mv):
                        v = x2 * mv + y2
                        if u < v and ((x1 == x2) ^ (y1 == y2)):
                            edges.append((u, v))
        R_rk = make_rate_matrix(d, edges, FHALF, FHALF)
        S_rk, b1_rk = build_bsm_exact(d, R_rk, 0)
        if mv <= 3:
            B1_r, B2_r, _ = build_full_cartan_weight_ew_exact(d, R_rk, 0)
            SF_r, b1F_r = exact_schur_from_cartan(B1_r, B2_r)
            assert SF_r == S_rk and b1F_r == b1_rk
        k_ex = Fraction(mv - 2, 4) + Fraction(1, mv * mv)
        in_r = certify_bsm_exact_min(S_rk, b1_rk, k_ex)
        od_r = offdiag_1x1_min_exact(d, R_rk)
        assert od_r >= k_ex
        s3["rook"][f"K_{mv}xK_{mv}"] = {
            "kappa_exact": str(k_ex),
            "full_cartan_match": mv <= 3,
            "inertia_at_min": list(in_r),
            "offdiag_min": str(od_r),
        }
    cert["suites"]["suite3_bipartite_and_rook"] = s3

    # ------------------------------------------------------------------------
    # SUITE 4: D_4 Root-System Contact Graph (24v, 8-reg, 96e), A_3, Octahedron
    # ------------------------------------------------------------------------
    s4 = {}
    roots = []
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i] = si
                    v[j] = sj
                    roots.append(tuple(v))
    assert len(roots) == 24
    d4_edges = [(i, j) for i in range(24) for j in range(i + 1, 24)
                if sum(roots[i][k] * roots[j][k] for k in range(4)) == 1]
    assert len(d4_edges) == 96
    R_d4 = make_rate_matrix(24, d4_edges, FHALF, FHALF)
    B1_d4, B2_d4, _ = build_full_cartan_weight_ew_exact(24, R_d4, 0)
    S_d4_full, b1_d4_full = exact_schur_from_cartan(B1_d4, B2_d4)
    S_d4_bsm, b1_d4_bsm = build_bsm_exact(24, R_d4, 0)
    assert S_d4_full == S_d4_bsm and b1_d4_full == b1_d4_bsm
    # Verify exact Bose-Mesner 192*M^(0) entries in {649, -215, 25, 73}
    entries_192 = sorted({int(192 * x) for row in S_d4_bsm for x in row})
    assert entries_192 == [-215, 25, 73, 649]
    in_d4 = certify_bsm_exact_min(S_d4_bsm, b1_d4_bsm, Fraction(19, 24))
    assert in_d4 == (7, 1, 0)
    od_d4 = offdiag_1x1_min_exact(24, R_d4)
    assert od_d4 == Fraction(19, 4)
    s4["D4_root_contact_graph"] = {
        "vertices": 24,
        "edges": 96,
        "full_46x46_cartan_match": True,
        "bose_mesner_192_entries": entries_192,
        "kappa_exact_global": "19/24",
        "inertia_at_19_24": list(in_d4),
        "offdiag_1x1_min": str(od_d4),
    }

    # A_3 Cuboctahedron (12v, 4-reg, T=1)
    a3_roots = []
    for i in range(4):
        for j in range(4):
            if i != j:
                v = [0, 0, 0, 0]
                v[i] = 1
                v[j] = -1
                a3_roots.append(tuple(v))
    a3_edges = [(i, j) for i in range(12) for j in range(i + 1, 12)
                if sum(a3_roots[i][k] * a3_roots[j][k] for k in range(4)) == 1]
    R_a3 = make_rate_matrix(12, a3_edges, FHALF, FHALF)
    B1_a3, B2_a3, _ = build_full_cartan_weight_ew_exact(12, R_a3, 0)
    S_a3_full, b1_a3_full = exact_schur_from_cartan(B1_a3, B2_a3)
    S_a3_bsm, b1_a3_bsm = build_bsm_exact(12, R_a3, 0)
    assert S_a3_full == S_a3_bsm and b1_a3_full == b1_a3_bsm
    in_a3 = certify_bsm_exact_min(S_a3_bsm, b1_a3_bsm, Fraction(1, 4))
    od_a3 = offdiag_1x1_min_exact(12, R_a3)
    assert od_a3 == Fraction(9, 4)
    s4["A3_cuboctahedron"] = {
        "full_cartan_match": True,
        "kappa_exact_global": "1/4",
        "universal_ceiling": "1/3",
        "inertia_at_1_4": list(in_a3),
        "offdiag_1x1_min": str(od_a3),
    }

    # Octahedron K_{2,2,2} (6v, 4-reg, T=2)
    oct_edges = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i // 2) != (j // 2)]
    R_oct = make_rate_matrix(6, oct_edges, FHALF, FHALF)
    B1_o, B2_o, _ = build_full_cartan_weight_ew_exact(6, R_oct, 0)
    S_o_full, b1_o_full = exact_schur_from_cartan(B1_o, B2_o)
    S_o_bsm, b1_o_bsm = build_bsm_exact(6, R_oct, 0)
    assert S_o_full == S_o_bsm and b1_o_full == b1_o_bsm
    in_o = certify_bsm_exact_min(S_o_bsm, b1_o_bsm, Fraction(2, 3))
    od_o = offdiag_1x1_min_exact(6, R_oct)
    s4["Octahedron_K222"] = {
        "full_cartan_match": True,
        "kappa_exact_global": "2/3",
        "inertia_at_2_3": list(in_o),
        "offdiag_1x1_min": str(od_o),
    }
    cert["suites"]["suite4_d4_and_root_atlas"] = s4

    # ------------------------------------------------------------------------
    # SUITE 5: Minimal Dimension d_min = 3 Positive Healing (Full 27x27 Q(i))
    #          & d = 2 No-Go Full 8x8 Q(i) Cross-Check
    # ------------------------------------------------------------------------
    s5 = {"d3_5jump": {}, "d3_4jump": {}, "d2_nogo": {}}

    def E3(i, j, coeff=Z1):
        M = qi_mat_zero(3)
        M[i][j] = coeff
        return M

    # 5-jump qutrit family with g = 4 (sqrt(g)=2), h = 4 (sqrt(h)=2), exact rational eps!
    for eps_f, k_lo, k_hi in [
        (Fraction(2, 1), Fraction(198, 100), Fraction(199, 100)),
        (Fraction(1, 1), Fraction(48, 100), Fraction(49, 100)),
        (Fraction(1, 2), Fraction(11, 100), Fraction(12, 100)),
    ]:
        L1 = qi_mat_add(E3(1, 0), E3(1, 2, QI(eps_f, F0)))
        L2 = E3(1, 0, QI(F2, F0))
        L3 = E3(0, 1, QI(F2, F0))
        L4 = E3(1, 2, QI(F2, F0))
        L5 = qi_mat_zero(3)
        L5[0][0] = QI(F2, F0)
        L5[2][2] = QI(-F2, F0)
        Ls = [L1, L2, L3, L4, L5]
        H_p = qi_mat_zero(3)
        H_p[2][0] = QI(F0, eps_f / F2)
        H_p[0][2] = QI(F0, -eps_f / F2)
        H_0 = qi_mat_zero(3)
        H_m = [[-x for x in row] for row in H_p]

        # Exact gauge orthogonality against ALL 10 generators
        for La in Ls:
            Ld = qi_mat_dag(La)
            G_re = qi_mat_add(Ld, La)
            G_im = [[(Ld[i][j] - La[i][j]) * ZI_UNIT for j in range(3)] for i in range(3)]
            assert qi_trace(qi_mat_mul(H_p, G_re)).is_zero()
            assert qi_trace(qi_mat_mul(H_p, G_im)).is_zero()

        Q1_p, Q2_p = build_gksl_Q1_Q2_qi(3, Ls, H_p)
        br_p = certify_qi_bracket(Q1_p, Q2_p, k_lo, k_hi)
        Q1_0, Q2_0 = build_gksl_Q1_Q2_qi(3, Ls, H_0)
        in_0 = certify_qi_neg_infinity(Q1_0, Q2_0)
        Q1_m, Q2_m = build_gksl_Q1_Q2_qi(3, Ls, H_m)
        in_m = certify_qi_neg_infinity(Q1_m, Q2_m)
        s5["d3_5jump"][f"eps_{eps_f}"] = {
            "gauge_orth_exact": True,
            "bracket_plus_H": [str(k_lo), str(k_hi)],
            "inertia_plus_H": br_p,
            "inertia_0_at_minus1e5": in_0,
            "inertia_minus_H_at_minus1e5": in_m,
        }

    # 4-jump minimal qutrit variant (drop L2 = 2*E10) at eps = 1/2, g = 4, h = 4
    eps4 = Fraction(1, 2)
    L1_4 = qi_mat_add(E3(1, 0), E3(1, 2, QI(eps4, F0)))
    L3_4 = E3(0, 1, QI(F2, F0))
    L4_4 = E3(1, 2, QI(F2, F0))
    L5_4 = qi_mat_zero(3)
    L5_4[0][0] = QI(F2, F0)
    L5_4[2][2] = QI(-F2, F0)
    Ls4 = [L1_4, L3_4, L4_4, L5_4]
    H4 = qi_mat_zero(3)
    H4[2][0] = QI(F0, eps4 / F2)
    H4[0][2] = QI(F0, -eps4 / F2)
    for La in Ls4:
        Ld = qi_mat_dag(La)
        G_re = qi_mat_add(Ld, La)
        G_im = [[(Ld[i][j] - La[i][j]) * ZI_UNIT for j in range(3)] for i in range(3)]
        assert qi_trace(qi_mat_mul(H4, G_re)).is_zero()
        assert qi_trace(qi_mat_mul(H4, G_im)).is_zero()
    Q1_4, Q2_4 = build_gksl_Q1_Q2_qi(3, Ls4, H4)
    br_4 = certify_qi_bracket(Q1_4, Q2_4, Fraction(13, 1000), Fraction(15, 1000))
    Q1_40, Q2_40 = build_gksl_Q1_Q2_qi(3, Ls4, qi_mat_zero(3))
    in_40 = certify_qi_neg_infinity(Q1_40, Q2_40)
    s5["d3_4jump"]["eps_1_2"] = {
        "gauge_orth_exact": True,
        "bracket_plus_H": ["13/1000", "15/1000"],
        "inertia_plus_H": br_4,
        "inertia_0_at_minus1e5": in_40,
    }

    # d = 2 No-Go 8x8 Q(i) exact audit for L = sigma_z + E_{01} (a = b = 1)
    L_d2 = [[Z1, Z1], [Z0, -Z1]]
    H_d2_0 = qi_mat_zero(2)
    H_d2_perp = [[Z1, QI(-F2, F0)], [QI(-F2, F0), -Z1]]  # b*sz - 2*a*sx
    H_d2_yhalf = [[Z0, QI(F0, -FHALF)], [QI(F0, FHALF), Z0]]  # y = 1/2 * sy (kills [K,L]_{1,0}!)
    for name, Hd2 in [("H_0", H_d2_0), ("H_perp", H_d2_perp), ("H_y_half", H_d2_yhalf)]:
        Q1_2, Q2_2 = build_gksl_Q1_Q2_qi(2, [L_d2], Hd2)
        s5["d2_nogo"][name] = {"inertia_at_minus1e5": certify_qi_neg_infinity(Q1_2, Q2_2)}

    cert["suites"]["suite5_d3_minimal_healing_and_d2_nogo"] = s5

    # Deterministic SHA-256 digest
    payload = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(payload).hexdigest()
    cert["master_sha256"] = digest
    out_path = script_path.parent / "c18_exact_certificate.json"
    out_path.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"ALL 5 EXACT ZERO-FLOAT SUITES PASSED | AST={ast_status} | master_sha256={digest}")


if __name__ == "__main__":
    main()
