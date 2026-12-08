# Discrete Bonnet–Myers diameter theorem for Ollivier–Ricci curvature

If every edge of a connected locally finite graph has strictly positive Ollivier–Ricci curvature $\kappa_\alpha(u, v) \ge k_0 > 0$ (or Lin–Lu–Yau curvature $\kappa_{\mathrm{LLY}}(u, v) \ge k_0 > 0$), then the graph is finite with diameter bounded by $2(1 - \alpha)/k_0$ (respectively $2/k_0$).

Let $G = (V, E)$ be a connected locally finite simple graph without isolated vertices, endowed with the shortest-path hop metric $d_G$.

1. *Fixed idleness $\alpha \in [0, 1)$:* If $\kappa_\alpha(u, v) \ge k_0 > 0$ for every edge $\{u, v\} \in E$, then $G$ is finite and its diameter satisfies

$$\operatorname{diam}(G) = \sup_{x, y \in V} d_G(x, y) \le \frac{2(1 - \alpha)}{k_0}.$$

2. *Lin–Lu–Yau limit form:* If $\kappa_{\mathrm{LLY}}(u, v) \ge k_0 > 0$ for every edge $\{u, v\} \in E$, then $G$ is finite and

$$\operatorname{diam}(G) \le \frac{2}{k_0}.$$

In particular, the Lin–Lu–Yau bound is sharp on every hypercube $Q_d$ ($d \ge 1$), where $\kappa_{\mathrm{LLY}} = 2/d$ and $\operatorname{diam}(Q_d) = d = 2/k_0$. This is the discrete metric-Markov analogue of the smooth [Bonnet–Myers theorem](../../../../Geometry/riemannian-geometry/sphere-theorem/comparison-geometry/bonnet-myers-theorem.md); weakening $k_0 > 0$ to $k_0 = 0$ fails on the infinite path $\mathbb{Z}$ (where $\kappa_\alpha = 0$ and $\operatorname{diam} = +\infty$).

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov chain and graph](ollivier-ricci-curvature.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Bonnet–Myers theorem](../../../../Geometry/riemannian-geometry/sphere-theorem/comparison-geometry/bonnet-myers-theorem.md)

## Proof depends on

- [Ollivier–Ricci coarse curvature of a Markov chain and graph](ollivier-ricci-curvature.md)
- [Lin–Lu–Yau limit Ricci curvature of a graph](lin-lu-yau-limit-ricci-curvature.md)
- [Wasserstein distance as an infimum over couplings](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md)

## Sources

- Y. Ollivier, [Ricci curvature of Markov chains on metric spaces](https://doi.org/10.1016/j.jfa.2008.11.001), *Journal of Functional Analysis* 256 (2009), 810–864, Proposition 23 (p. 829).
- Y. Lin, L. Lu, and S.-T. Yau, [Ricci curvature of graphs](https://doi.org/10.2748/tmj/1325886283), *Tohoku Mathematical Journal* 63 (2011), 605–627, Theorem 4.1 (p. 617).
