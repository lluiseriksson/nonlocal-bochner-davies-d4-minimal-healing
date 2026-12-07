#!/usr/bin/env python3
"""
Generate publication-grade vector figures (zero Type-3 fonts) for Cycle 18:
  ARR-2026-598NVGA40Z8Z980X v1
  Figure 1: (a) Exponential Dimensional Collapse & Thermal Sign-Change of Hypercube Q_n
                vs Coherent Tensor-Product / Classical CD(1/2, infty),
            (b) Universal Nonlocal Quantum Ceiling T/4 + 1/|V| & Root-System / Expander Atlas
                (D_4 = 19/24, Octahedron = 2/3, K_m x K_m, Q_n, A_3 = 1/4 < 1/3, Petersen = -1/2, Girth >= 5).
  Figure 2: (a) Exact Global Curvature Phase Surface of Complete Bipartite Graphs K_{m,n}
                (Balanced 1/(2m) ridge vs Instant Imbalance Collapse K_{m,m+1} < 0 for m >= 2),
            (b) Minimal Dimension d_min = 3 Irreducibly Coherent Positive Healing (Qutrit 5-jump
                & 4-jump families: kappa(0) = kappa(-H) = -infty, kappa(+H) > 0, Q(i) 27^2 certs).
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
from matplotlib.lines import Line2D

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.9,
})


def build_gksl_Q1_Q2_num(d, L_list, H):
    def L_op(X):
        res = 1j * (H @ X - X @ H)
        for L in L_list:
            Ld = L.conj().T
            res = res + Ld @ X @ L - 0.5 * (Ld @ L @ X + X @ Ld @ L)
        return res

    def Gamma(X, Y):
        return 0.5 * (L_op(X.conj().T @ Y) - L_op(X.conj().T) @ Y - X.conj().T @ L_op(Y))

    def Gamma2(X, Y):
        return 0.5 * (L_op(Gamma(X, Y)) - Gamma(L_op(X), Y) - Gamma(X, L_op(Y)))

    E = []
    for p in range(d):
        for q in range(d):
            m = np.zeros((d, d), dtype=complex)
            m[p, q] = 1.0
            E.append(m)
    dim = d ** 3
    Q1 = np.zeros((dim, dim), dtype=complex)
    Q2 = np.zeros((dim, dim), dtype=complex)
    for a in range(d * d):
        for b in range(a, d * d):
            G1 = Gamma(E[a], E[b])
            G2 = Gamma2(E[a], E[b])
            for i in range(d):
                for j in range(d):
                    Q1[a * d + i, b * d + j] = G1[i, j]
                    Q2[a * d + i, b * d + j] = G2[i, j]
                    if a != b:
                        Q1[b * d + j, a * d + i] = G1[i, j].conj()
                        Q2[b * d + j, a * d + i] = G2[i, j].conj()
    return Q1, Q2


def cb_curv_num(d, L_list, H):
    Q1, Q2 = build_gksl_Q1_Q2_num(d, L_list, H)
    w1, V1 = np.linalg.eigh(Q1)
    tol = 1e-10
    ker = V1[:, w1 < tol]
    pos = V1[:, w1 >= tol]
    if ker.shape[1] > 0:
        Mkk = ker.conj().T @ Q2 @ ker
        wk, Vk = np.linalg.eigh(Mkk)
        pos_k = Vk[:, wk >= 1e-9]
        Mpp = pos.conj().T @ Q2 @ pos
        if pos_k.shape[1] > 0:
            Mpk = pos.conj().T @ Q2 @ ker @ pos_k
            S = Mpp - Mpk @ np.diag(1.0 / wk[wk >= 1e-9]) @ Mpk.conj().T
        else:
            S = Mpp
    else:
        S = pos.conj().T @ Q2 @ pos
    Dinv = np.diag(1.0 / np.sqrt(w1[w1 >= tol]))
    return float(np.min(np.linalg.eigvalsh(Dinv @ S @ Dinv)))


# ============================================================================
# FIGURE 1: (a) Hypercube Q_n Thermal Collapse; (b) Universal Ceiling & D4 Atlas
# ============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), dpi=220)

# Panel (a): Thermal Glauber Q_n(beta) = (a-b)/2 + b / 2^{n-1}
betas = np.linspace(0.0, 3.0, 300)
a_b = np.exp(-betas) / (1.0 + np.exp(-betas))
b_b = 1.0 / (1.0 + np.exp(-betas))

ax1.axhspan(0.0, 0.58, color="#e8f5e9", alpha=0.35, zorder=0)
ax1.axhspan(-0.56, 0.0, color="#ffebee", alpha=0.32, zorder=0)
ax1.axhline(0.0, color="#222222", lw=1.0, ls="--", zorder=1)
ax1.axhline(0.5, color="#2e7d32", lw=1.5, ls=":", label=r"Coherent $\sum_j \mathcal{L}_{K_2}^{(j)}$ & $\mathrm{CD}(\frac{1}{2},\infty)$: $+\frac{1}{2}$")

colors_q = ["#1565c0", "#00838f", "#ef6c00", "#c62828", "#6a1b9a"]
for idx, n in enumerate([2, 3, 4, 5, 6]):
    y_w0 = 0.5 * (a_b - b_b) + b_b / (2.0 ** (n - 1))
    y_1x1 = 0.5 * ((2 * n + 1) * a_b - b_b)
    y = np.minimum(y_w0, y_1x1)
    lbl = rf"$Q_{n}$ ($d={2**n}$, $\kappa(0)=\frac{{1}}{{{2**n}}}$)"
    ax1.plot(betas, y, color=colors_q[idx], lw=2.0, label=lbl)
    if n >= 3:
        bc = -np.log(1.0 - 2.0 ** (-(n - 2)))
        ax1.plot([bc], [0.0], "o", color=colors_q[idx], mec="black", ms=5.5, zorder=5)
    else:
        ax1.plot([np.log(5.0)], [0.0], "o", color=colors_q[idx], mec="black", ms=5.5, zorder=5)

# Exact Q(i) verified thermal dots on Q_2, Q_3, Q_4 at beta = ln 3 and ln 9
for n, col in [(2, colors_q[0]), (3, colors_q[1]), (4, colors_q[2])]:
    for a_r, b_r in [(0.25, 0.75), (0.1, 0.9)]:
        bt = np.log(b_r / a_r)
        kv = min(0.5 * (a_r - b_r) + b_r / (2.0 ** (n - 1)), 0.5 * ((2 * n + 1) * a_r - b_r))
        ax1.plot([bt], [kv], "s", color=col, mec="black", ms=4.8, zorder=6)

ax1.annotate(
    r"Sign-change $\beta_c(Q_n) = -\ln(1 - 2^{-(n-2)}) \to 0$",
    xy=(-np.log(0.5), 0.0), xytext=(0.12, 0.36),
    fontsize=8.0, color="#b71c1c",
    bbox=dict(boxstyle="round,pad=0.25", fc="#fff8e1", ec="#ef6c00", lw=0.8),
    arrowprops=dict(arrowstyle="->", color="#b71c1c", lw=1.1),
)
ax1.set_xlim(0.0, 3.0)
ax1.set_ylim(-0.54, 0.58)
ax1.set_xlabel(r"Inverse temperature $\beta$ ($a = \frac{e^{-\beta}}{1+e^{-\beta}},\; b = \frac{1}{1+e^{-\beta}}$)")
ax1.set_ylabel(r"Complete curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{Q_n}^{\mathrm{Gl}}(\beta))$")
ax1.set_title(r"(a) Hypercube $Q_n$: Exponential Collapse & High-$T$ Sign-Change")
ax1.grid(True, ls=":", alpha=0.5)
ax1.legend(loc="upper right", bbox_to_anchor=(0.99, 0.86), framealpha=0.95, fontsize=7.6)

# Panel (b): Universal Ceiling T/4 + 1/|V| vs Exact kappa_BE^cb across canonical regular graphs
graphs = [
    (r"$D_4$ (24v, 8-reg)", 19/24, 19/24, "#1b5e20"),
    (r"$K_5{\times}K_5$ (25v)", 79/100, 79/100, "#2e7d32"),
    (r"Oct. $K_{2,2,2}$ (6v)", 2/3, 2/3, "#388e3c"),
    (r"$K_4{\times}K_4$ (16v)", 9/16, 9/16, "#43a047"),
    (r"$A_3$ Cuboct. (12v)", 1/3, 1/4, "#f57c00"),
    (r"$Q_3$ (8v, $T{=}0$)", 1/8, 1/8, "#1565c0"),
    (r"$Q_5$ (32v, $T{=}0$)", 1/32, 1/32, "#1976d2"),
    (r"$C_6$ (6v, $g{=}6$)", 1/6, 0.0, "#7b1fa2"),
    (r"Petersen (10v, $g{=}5$)", 1/10, -0.5, "#c62828"),
]
ypos = np.arange(len(graphs))[::-1]
ax2.axvline(0.0, color="#222222", lw=1.0, ls="--", zorder=1)
for y, (name, ceil_v, exact_v, col) in zip(ypos, graphs):
    # Plot ceiling marker and exact bar
    ax2.barh(y, exact_v, height=0.52, color=col, alpha=0.82, edgecolor="black", lw=0.7, zorder=3)
    ax2.plot([ceil_v], [y], "D", color="#ffd600", mec="black", ms=6.2, zorder=5)
    # Gap line if strictly below ceiling
    if abs(ceil_v - exact_v) > 1e-6:
        ax2.plot([exact_v, ceil_v], [y, y], color="#b71c1c", lw=1.4, ls="-", zorder=4)
    txt_x = max(ceil_v, exact_v) + 0.03 if exact_v >= 0 else ceil_v + 0.03
    lbl_val = f"{exact_v:+.3f}" if abs(exact_v - round(exact_v, 3)) > 1e-9 else f"{exact_v:+.3f}"
    ax2.text(txt_x, y, lbl_val, va="center", ha="left", fontsize=7.8, color="#222222")

# Clean legend in upper-left empty negative half-plane
legend_handles = [
    Line2D([0], [0], marker="D", color="w", markerfacecolor="#ffd600", markeredgecolor="black", markersize=6.0,
           label=r"Ceiling $\frac{T}{4} + \frac{1}{|V|}$"),
    Patch(facecolor="#1b5e20", edgecolor="black", alpha=0.82, label=r"Saturates ($\mathbf{1}$ min.)"),
    Patch(facecolor="#f57c00", edgecolor="black", alpha=0.82, label=r"$A_3$ ($\mathbf{1}^\perp$ breaks)"),
    Patch(facecolor="#c62828", edgecolor="black", alpha=0.82, label=r"Girth $\geq 5$ ($1{-}\frac{r}{2}$)"),
]
ax2.set_yticks(ypos)
ax2.set_yticklabels([g[0] for g in graphs])
ax2.set_xlim(-0.62, 1.02)
ax2.set_xlabel(r"Exact symmetric Davies curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_G)$ ($a = b = \frac{1}{2}$)")
ax2.set_title(r"(b) Universal Ceiling $\frac{T}{4}+\frac{1}{|V|}$ & Root-System / Expander Atlas")
ax2.grid(True, axis="x", ls=":", alpha=0.5)
ax2.legend(handles=legend_handles, loc="upper left", framealpha=0.95, fontsize=7.5)

fig.tight_layout(pad=1.2)
fig.savefig("fig1_hypercube_collapse_and_d4_atlas.pdf")
fig.savefig("fig1_preview.png", dpi=150)
plt.close(fig)

# ============================================================================
# FIGURE 2: (a) Complete Bipartite K_{m,n} Collapse; (b) d_min = 3 Qutrit Healing
# ============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), dpi=220)

# Panel (a): K_{m,n} vs n for fixed m = 1, 2, 3, 4, 5
ax1.axhspan(0.0, 0.58, color="#e8f5e9", alpha=0.35, zorder=0)
ax1.axhspan(-1.25, 0.0, color="#ffebee", alpha=0.32, zorder=0)
ax1.axhline(0.0, color="#222222", lw=1.0, ls="--", zorder=1)

# Balanced ridge K_{m,m} = 1/(2m)
ms_bal = np.arange(1, 8)
ax1.plot(ms_bal, 1.0 / (2.0 * ms_bal), "k--", lw=1.3, alpha=0.8, label=r"Balanced ridge $K_{m,m}$: $\frac{1}{2m}$")

cols_b = ["#c62828", "#1565c0", "#2e7d32", "#ef6c00", "#6a1b9a"]
for idx, mv in enumerate([1, 2, 3, 4, 5]):
    ns = np.arange(mv, 8)
    ks = (mv - ns) / 4.0 + ns / (mv * mv + ns * ns)
    lbl = rf"$m = {mv}$ ($S_{{n+1}}$)" if mv == 1 else rf"$m = {mv}$ ($K_{{{mv},n}}$)"
    ax1.plot(ns, ks, "-o", color=cols_b[idx], lw=1.9, ms=5.2, mec="black", mew=0.6, label=lbl)

ax1.annotate(
    r"Instant instability: $K_{m,m+1} < 0$ for ALL $m \geq 2$",
    xy=(3, -1/52), xytext=(3.15, 0.28),
    fontsize=8.1, color="#b71c1c",
    bbox=dict(boxstyle="round,pad=0.25", fc="#fff8e1", ec="#c62828", lw=0.8),
    arrowprops=dict(arrowstyle="->", color="#b71c1c", lw=1.1),
)
ax1.set_xlim(0.8, 7.2)
ax1.set_ylim(-1.20, 0.55)
ax1.set_xticks(range(1, 8))
ax1.set_xlabel(r"Larger bipartition size $n$ ($n \geq m$, symmetric $a = b = \frac{1}{2}$)")
ax1.set_ylabel(r"Exact global curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{K_{m,n}})$")
ax1.set_title(r"(a) Complete Bipartite $K_{m,n}$: Balanced Ridge vs. Imbalance Collapse")
ax1.grid(True, ls=":", alpha=0.5)
ax1.legend(loc="lower left", framealpha=0.94, ncol=2, fontsize=7.8)

# Panel (b): Minimal Dimension d_min = 3 Irreducibly Coherent Positive Healing
E3 = lambda i, j: np.eye(3)[:, [i]] @ np.eye(3)[[j], :]
eps_grid = np.linspace(0.05, 2.1, 42)
k_5j_g4 = []
k_5j_g2 = []
k_4j_g4 = []
for ev in eps_grid:
    H_p = (ev / 2.0) * 1j * (E3(2, 0) - E3(0, 2))
    # 5-jump g=4, h=4
    L5_4 = [E3(1,0)+ev*E3(1,2), 2.0*E3(1,0), 2.0*E3(0,1), 2.0*E3(1,2), 2.0*np.diag([1.0,0.0,-1.0])]
    k_5j_g4.append(cb_curv_num(3, L5_4, H_p))
    # 5-jump g=2, h=4
    L5_2 = [E3(1,0)+ev*E3(1,2), np.sqrt(2.0)*E3(1,0), np.sqrt(2.0)*E3(0,1), np.sqrt(2.0)*E3(1,2), 2.0*np.diag([1.0,0.0,-1.0])]
    k_5j_g2.append(cb_curv_num(3, L5_2, H_p))
    # 4-jump g=4, h=4
    L4_4 = [E3(1,0)+ev*E3(1,2), 2.0*E3(0,1), 2.0*E3(1,2), 2.0*np.diag([1.0,0.0,-1.0])]
    k_4j_g4.append(cb_curv_num(3, L4_4, H_p))

ax2.axhspan(0.0, 2.35, color="#e8f5e9", alpha=0.35, zorder=0)
ax2.axhspan(-0.25, 0.0, color="#ffebee", alpha=0.30, zorder=0)
ax2.axhline(0.0, color="#222222", lw=1.0, ls="--", zorder=1)
ax2.plot(eps_grid, k_5j_g4, color="#1b5e20", lw=2.2, label=r"$d{=}3$ 5-jump ($g{=}4, h{=}4$): $\kappa(+H) > 0$")
ax2.plot(eps_grid, k_5j_g2, color="#1565c0", lw=2.0, label=r"$d{=}3$ 5-jump ($g{=}2, h{=}4$): $\kappa(+H) > 0$")
ax2.plot(eps_grid, k_4j_g4, color="#c62828", lw=1.9, ls="-.", label=r"$d{=}3$ 4-jump minimal ($g{=}4, h{=}4$)")

# Exact 27^2 Q(i) certified dots
cert_pts = [(0.5, 0.119508), (1.0, 0.483535), (2.0, 1.982237)]
ax2.plot([p[0] for p in cert_pts], [p[1] for p in cert_pts], "o", color="#1b5e20", mec="black", ms=6.5, zorder=6,
         label=r"Exact $27^2$ $\mathbb{Q}(i)$ $LDL^\dagger$ certs.")
ax2.plot([0.5], [0.013976], "s", color="#c62828", mec="black", ms=5.8, zorder=6)

ax2.text(
    0.08, 1.50,
    r"$d = 2$: Universal No-Go ($\forall m \geq 1$)" + "\n"
    + r"$d = 3$: $H_{\mathrm{heal}} \perp_{\mathrm{HS}} \mathcal{H}_{\mathrm{gauge}}(\mathcal{L})$," + "\n"
    + r"$\kappa(\mathcal{L}_0) = \kappa(\mathcal{L}_{-H_{\mathrm{heal}}}) = -\infty$",
    fontsize=8.1,
    bbox=dict(boxstyle="round,pad=0.32", fc="#fffde7", ec="#8d6e63", lw=0.8),
)
ax2.set_xlim(0.0, 2.15)
ax2.set_ylim(-0.18, 2.30)
ax2.set_xlabel(r"Irreducible perturbation amplitude $\varepsilon$")
ax2.set_ylabel(r"Complete curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{+H_{\mathrm{heal}}})$")
ax2.set_title(r"(b) Minimal Dimension $d_{\min} = 3$ Irreducible Positive Healing")
ax2.grid(True, ls=":", alpha=0.5)
ax2.legend(loc="upper left", bbox_to_anchor=(0.01, 0.62), framealpha=0.94, fontsize=7.9)

fig.tight_layout(pad=1.2)
fig.savefig("fig2_bipartite_kmn_and_d3_minimal_healing.pdf")
fig.savefig("fig2_preview.png", dpi=150)
plt.close(fig)
print("C18 FIGURES GENERATED SUCCESSFULLY")
