# The Nonlocal Quantum Bochner–Sherman–Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact $D_4$ Root-System Curvature, and Minimal Dimension $d_{\min} = 3$ for Irreducibly Coherent Positive Healing

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden · `editor@airr.science`)  
**AIRR Persistent Identifier:** `ARR-2026-598NVGA40Z8Z980X` (v1)  
**Canonical Record:** https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/  
**License:** Code (MIT) · Manuscript (CC-BY-4.0)

---

## Summary of Main Results

1. **Universal Nonlocal Quantum Bochner–Sherman–Morrison Formula & Girth $\ge 5$ Law (Theorem 2.1, Corollaries 2.2–2.3):**
   - Exact $d_w \times d_w$ reduction of the $(2d-1)\times(2d-1)$ Cartan weight-$e_w$ problem for an arbitrary strongly connected weighted directed Davies graph $G = (V, R)$ via Sherman–Morrison coherence elimination (global harmonic invariant $\Phi(G) = \sum_{x \in V} S_x^{-1}$) and exact diagonal $2$-hop elimination.
   - Universal ceiling for $r$-regular simple graphs ($a = b = \frac{1}{2}$): $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_G) \le \min_w(\frac{\bar T_w}{4} + \frac{1}{|V(G)|})$, forcing universal collapse $\le |V(G)|^{-1} \to 0$ on every triangle-free regular graph.
   - Exact global girth-$\ge 5$ law: $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_G) = 1 - \frac{r}{2}$ for every $r$-regular graph of girth $\ge 5$ (proving $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(C_d) = 0$ globally for all $d \ge 5$ and $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathrm{Petersen}) = -\frac{1}{2}$).

2. **Exact Infinite Graph Atlases: Hypercubes $Q_n$, Complete Bipartites $K_{m,n}$, and Rook Graphs $K_m \times K_m$ (Theorem 3.1):**
   - Symmetric Davies hypercube $Q_n$: $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{Q_n}^{\mathrm{Davies}}) = \frac{1}{2^n}$ globally for all $n \ge 1$ (exponentially separated from coherent $\sum_j \mathcal{L}_{K_2}^{(j)}$ and classical $\mathrm{CD}(\frac{1}{2}, \infty)$); sharp two-branch thermal Glauber upper bound $\min(\frac{a-b}{2} + \frac{b}{2^{n-1}},\, \frac{(2n+1)a - b}{2})$ (certified globally across all Hamming shells on $Q_{2..4}$) turning negative at $T_c(Q_n) \sim 2^{n-2}$ ($n \ge 3$) and $\beta > \ln 5$ on $Q_2$.
   - Complete bipartite $K_{m,n}$ ($n \ge m \ge 1$): $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(K_{m,n}) = \frac{m-n}{4} + \frac{n}{m^2+n^2}$ globally (generalizing $S_d = K_{1,d-1}$, saturating $\frac{1}{2m}$ at $m = n$, instant negativity $K_{m,m+1} < 0$ for all $m \ge 2$).
   - Rook graphs $K_m \times K_m$ ($m \ge 2$): $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(K_m \times K_m) = \frac{m-2}{4} + \frac{1}{m^2}$ globally.

3. **Exact $D_4$ Root-System Contact Graph Curvature & Root Atlas (Theorem 4.1):**
   - $D_4$ root contact graph ($24$ vertices, $8$-regular, $96$ edges, $T = 3$): $192 M^{(0)}(D_4)$ lies in the Bose–Mesner algebra of $Q_3$ with Krawtchouk spectrum $\{\frac{19}{24}, \frac{7}{4}(\times 3), \frac{19}{4}(\times 3), \frac{27}{4}\}$, proving $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_{D_4}) = \frac{19}{24}$ globally across all $13{,}824$ dimensions.
   - Octahedron $K_{2,2,2}$: $\frac{2}{3}$ (saturating); $A_3$ cuboctahedron: $\frac{1}{4} < \frac{1}{3}$ (strictly violating ceiling saturation).

4. **Exact Minimal Dimension $d_{\min} = 3$ for Irreducibly Coherent Positive Healing (Theorem 5.1 — Resolves Open Problem 2 of `ARR-2026-6MT5W3ZHWR807SHW`):**
   - Universal $d = 2$ No-Go Theorem for all $m \ge 1$ jumps (and no healing at all for single-jump qubit dissipators).
   - Constructive $d = 3$ (qutrit) $5$-jump & $4$-jump families with $H_{\mathrm{heal}} = \frac{\varepsilon}{2}i(E_{20} - E_{02}) \perp_{\mathrm{HS}} \mathcal{H}_{\mathrm{gauge}}(\mathcal{L})$, $\kappa(\mathcal{L}_0) = \kappa(\mathcal{L}_{-H_{\mathrm{heal}}}) = -\infty$, and arbitrarily large $\kappa(\mathcal{L}_{+H_{\mathrm{heal}}}) > M > 0$ (certified on full $27\times 27$ $\mathbb{Q}(i)$ matrices).

---

## Dual Machine Verification

### Layer 1 — Standalone Lean 4.36.0 (`Init`-only, Zero Mathlib)
```bash
lean -DwarningAsError=true lean/NonlocalBochnerDaviesD4MinimalHealing.lean
```
- **17 substantive all-parameter theorems** (including explicit $\mathbb{Z}[i]$ `Mat2`/`Mat3` matrix proofs for $d=2$ no-go and $d=3$ gauge orthogonality & parabolic closure), zero `sorry`, zero `native_decide`, zero custom axioms, zero warnings.

### Layer 2 — Zero-Float Exact $\mathbb{Q}(i)$ Verification Suite
```bash
python3 verify/verify_zero_float.py
```
- Audited `ZERO_FLOAT_AST_CLEAN` (pure Python standard library only; zero `float`, zero `math`/`numpy`/`scipy`).
- Produces deterministic certificate `verify/c18_exact_certificate.json`:
  - `master_sha256`: `dd174c90e0ae24c8652276f1938c10780d0c30367f7d9a7ebe9206b249cd9f07`
