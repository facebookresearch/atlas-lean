# Ollivier–Ricci coarse curvature of a Markov chain and graph

On a metric space $(X, d)$ equipped with a Markov transition kernel $(m_x)_{x \in X}$, the Ollivier–Ricci curvature between distinct points $x$ and $y$ is $\kappa(x, y) = 1 - W_1(m_x, m_y)/d(x, y)$, measuring whether one-step neighborhoods contract or expand under $1$-Wasserstein optimal transport.

Let $(X, d)$ be a Polish metric space equipped with a measurable family of Borel probability measures $(m_x)_{x \in X}$ having finite first moments ($\int_X d(x_0, z)\,dm_x(z) < \infty$ for every $x \in X$). For any two distinct points $x, y \in X$ ($d(x, y) > 0$), the *coarse (Ollivier–Ricci) curvature* along $(x, y)$ is

$$\kappa(x, y) = 1 - \frac{W_1(m_x, m_y)}{d(x, y)},$$

where $W_1(m_x, m_y)$ is the [$1$-Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md) with respect to $d$.

**Specialization to graphs.** Let $G = (V, E)$ be a locally finite simple connected graph without isolated vertices, endowed with the shortest-path hop distance $d_G$. For an idleness parameter $\alpha \in [0, 1)$, the *$\alpha$-lazy simple random walk* kernel at $x \in V$ is

$$m_x^\alpha(z) = \begin{cases} \alpha & \text{if } z = x, \\ \dfrac{1 - \alpha}{\deg(x)} & \text{if } z \sim x, \\ 0 & \text{otherwise,} \end{cases}$$

where $\deg(x) \ge 1$ is the degree of $x$ (the case $\alpha = 1/2$ is the standard [lazy random walk](../../../../GraphTheory/graph-families-and-operations/expander-graphs/lazy-walk.md), and $\kappa_{1/2}(u, v) \ge 0$ for all edges is [non-negative Ollivier–Ricci curvature](../../../../GraphTheory/graph-families-and-operations/expander-graphs/is-nonnegatively-curved.md)). For an edge $u \sim v$, $d_G(u, v) = 1$ and $\kappa_\alpha(u, v) = 1 - W_1(m_u^\alpha, m_v^\alpha)$.

## Depends on

- [Wasserstein distance as an infimum over couplings](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md)
- [Lazy random walk on a graph](../../../../GraphTheory/graph-families-and-operations/expander-graphs/lazy-walk.md)
- [Non-negative Ollivier–Ricci curvature](../../../../GraphTheory/graph-families-and-operations/expander-graphs/is-nonnegatively-curved.md)

## Proof depends on

- [Wasserstein distance as an infimum over couplings](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md)

## Sources

- Y. Ollivier, [Ricci curvature of Markov chains on metric spaces](https://doi.org/10.1016/j.jfa.2008.11.001), *Journal of Functional Analysis* 256 (2009), 810–864, Definition 3 and Example 1 (pp. 814–818).
- Y. Lin, L. Lu, and S.-T. Yau, [Ricci curvature of graphs](https://doi.org/10.2748/tmj/1325886283), *Tohoku Mathematical Journal* 63 (2011), 605–627, §1.
