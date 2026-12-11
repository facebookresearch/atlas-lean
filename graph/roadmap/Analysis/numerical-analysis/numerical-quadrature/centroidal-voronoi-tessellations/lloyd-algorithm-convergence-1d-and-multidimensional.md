# Convergence of Lloyd's algorithm in one and several dimensions

Under continuous Lloyd iteration $Z^{(n+1)} = T(Z^{(n)})$ on a bounded convex domain $\Omega$ with smooth positive density $\rho$, non-coalescing iterates accumulate exclusively on CVTs, converge globally whenever the CVT set is finite, and in one dimension with log-concave density converge globally to the unique $k$-point CVT.

Let $d \ge 1$, let $k \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded convex open domain, let $\rho \in C(\overline{\Omega})$ satisfy $0 < \rho_{\min} \le \rho(y) \le \rho_{\max} < \infty$, and define the Lloyd sequence $Z^{(n+1)} = T(Z^{(n)})$ starting from $Z^{(0)} \in \mathcal{U}_k$.

**(1) Multidimensional subsequential and global convergence (Du–Emelianenko–Ju).** Suppose the sequence $\{Z^{(n)}\}$ remains bounded away from generator coalescence (guaranteed, for instance, when $\mathcal{F}(Z^{(0)}) < \inf_{\overline{\Omega}^{k-1}} \mathcal{F}$, so no two generators can merge without raising $\mathcal{F}$). Then:

- the energy sequence $\mathcal{F}(Z^{(n)})$ decreases monotonically to a limit $\mathcal{F}^* \ge 0$, and the weighted squared step series $\sum_{n,i} m_i^{(n)} |z_i^{(n+1)} - z_i^{(n)}|^2$ is bounded by $\mathcal{F}(Z^{(0)})$;
- every cluster point $Z^*$ of $\{Z^{(n)}\}$ belongs to $\mathcal{U}_k$ and is a Centroidal Voronoi Tessellation ($T(Z^*) = Z^*$);
- if the set of $k$-point CVTs in $\Omega$ is finite (up to permutation), then the full sequence $\{Z^{(n)}\}$ converges to a single CVT.

**(2) One-dimensional global uniqueness and convergence (Kieffer; Du–Emelianenko–Ju).** Let $d = 1$ with $\Omega = (a, b)$ ($-\infty < a < b < \infty$), and suppose $\rho \in C^2([a, b])$ is strictly positive and **log-concave** ($(\log \rho)'' \le 0$ on $[a, b]$). Then for every $k \ge 1$, there exists a **unique** ordered $k$-point CVT $a < z_1^* < \dots < z_k^* < b$, and for every ordered initial configuration $a < z_1^{(0)} < \dots < z_k^{(0)} < b$, the Lloyd iterates $Z^{(n)}$ converge globally to $Z^*$.

## Depends on

- [Continuous Lloyd map and strict energy descent](continuous-lloyd-map-and-energy-descent.md)

## Proof depends on

- [Continuous Lloyd map and strict energy descent](continuous-lloyd-map-and-energy-descent.md)

## Sources

- [Q. Du, M. Emelianenko and L. Ju, *Convergence of the Lloyd Algorithm for Computing Centroidal Voronoi Tessellations*, SIAM J. Numer. Anal. 44(1) (2006), 102–119](https://doi.org/10.1137/040617364), Sections 2 and 3.
- [J. C. Kieffer, *Exponential rate of convergence for Lloyd's method I*, IEEE Trans. Inform. Theory 28(2) (1982), 205–210](https://doi.org/10.1109/tit.1982.1056482), Section II.
