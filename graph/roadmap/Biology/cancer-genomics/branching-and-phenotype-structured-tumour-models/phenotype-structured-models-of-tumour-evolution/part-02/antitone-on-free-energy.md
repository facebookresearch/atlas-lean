# The free energy is non-increasing without sources

Let $I \subseteq \mathbb R$ be open
and convex, let $\Omega \subseteq \mathbb R^d$ be open and bounded, let $P$ be model data
(`Model`) whose mobility tensors are positive semidefinite,
$\sum_{i,j} C_{ij}(u, s)\,\xi_j \xi_i \ge 0$ and $\sum_{m,l} D_{ml}(u, s)\,\eta_l \eta_m \ge 0$
for all $u$, $s$, $\xi$ and $\eta$, and let $X$ be a smooth solution on $I \times \Omega$
(`IsSmoothSolution`) with no source terms, $U(\varphi, \sigma) = 0$ and
$S(\varphi, \sigma) = 0$ at every $(t, x) \in I \times \Omega$, and with vanishing boundary
terms, $\int_\Omega \operatorname{div} F(t, x)\,dx = 0$ at every $t \in I$ for the energy flux
$F$ = `energyFlux`. Then the free energy $\mathcal E$ is antitone on $I$.

## Sources

- H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018), arXiv:1701.06656v1, Remark 2.1.
