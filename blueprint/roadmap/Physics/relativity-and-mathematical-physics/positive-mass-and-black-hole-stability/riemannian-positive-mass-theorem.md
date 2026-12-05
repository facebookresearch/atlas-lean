# Riemannian positive mass theorem (Schoen–Yau)

Every complete asymptotically flat Riemannian $3$-manifold with nonnegative scalar curvature has nonnegative ADM mass, with $m_{\mathrm{ADM}} = 0$ if and only if the manifold is isometric to Euclidean $\mathbb{R}^3$.

Let $(M, g)$ be a complete smooth asymptotically flat Riemannian $3$-manifold (with finitely many asymptotically flat ends of decay order $\tau > \frac{1}{2}$ and $R(g) \in L^1(M)$). Physically, $(M, g)$ models a time-symmetric ($k = 0$) initial data slice of a $3+1$ spacetime satisfying the dominant energy condition, which reduces via the Hamiltonian constraint to nonnegative scalar curvature $R(g) \ge 0$.

**Theorem (Schoen–Yau 1979).** Assume $R(g) \ge 0$ everywhere on $M$. Then:

1. **Positivity:** For every asymptotically flat end of $(M, g)$, the ADM mass satisfies

$$
m_{\mathrm{ADM}}(g) \ge 0.
$$

2. **Rigidity:** If $m_{\mathrm{ADM}}(g) = 0$ for some end, then $(M, g)$ has a single end and is globally isometric to flat Euclidean space $(\mathbb{R}^3, \delta)$.

The Schoen–Yau proof argues by contradiction: if $m_{\mathrm{ADM}}(g) < 0$, conformal deformation reduces to strictly positive scalar curvature with harmonic asymptotics $g = u^4 \delta$ (where $\Delta_\delta u = 0$ and $u(x) = 1 + \frac{m}{2r} + O(r^{-2})$) outside a compact set; minimizing area over disks with horizontal circular boundaries at infinity produces a complete stable minimal surface $\Sigma \subset (M, g)$ whose stability inequality and Gauss–Bonnet theorem contradict $R(g) > 0$. By inductive minimal hypersurface slicing, Schoen and Yau extended the theorem to dimensions $3 \le n \le 7$.

## Depends on

- [Asymptotically flat manifolds and ADM mass](asymptotically-flat-initial-data-and-adm-mass.md)
- [Bartnik's coordinate invariance of the ADM mass](bartnik-coordinate-invariance-of-adm-mass.md)

## Proof depends on

- [Bartnik's coordinate invariance of the ADM mass](bartnik-coordinate-invariance-of-adm-mass.md)

## Sources

- R. Schoen and S.-T. Yau, "On the proof of the positive mass conjecture in general relativity", *Communications in Mathematical Physics* 65 (1979), 45–76. https://doi.org/10.1007/BF01940959, Theorem 1 (minimal-surface proof of the Riemannian positive mass theorem in dimension three).
- R. Schoen and S.-T. Yau, "On the structure of manifolds with positive scalar curvature", *Manuscripta Mathematica* 28 (1979), 159–183. https://doi.org/10.1007/BF01647970, Theorem 1 (inductive minimal-hypersurface method extending the theorem to $3 \le n \le 7$).
- D. A. Lee, *Geometric Relativity*, Graduate Studies in Mathematics 201, AMS, 2019. https://doi.org/10.1090/gsm/201, Chapter 3, §3.2, Theorem 3.18 (complete proof of the Schoen–Yau Riemannian positive mass theorem).
