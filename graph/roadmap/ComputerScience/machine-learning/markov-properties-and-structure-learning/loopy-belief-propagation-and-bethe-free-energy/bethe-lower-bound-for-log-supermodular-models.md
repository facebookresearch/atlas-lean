# Ruozzi: the Bethe partition function lower-bounds the partition function of log-supermodular models

For attractive binary pairwise models, the Bethe approximation never overestimates the partition function: the exponential of the maximal negative Bethe free energy is at most the true partition function.

**Theorem (Ruozzi).** Let $p(x)\propto\prod_v\psi_v(x_v)\prod_{uv\in E}\psi_{uv}(x_u,x_v)$ be a pairwise model on binary variables $x\in\{0,1\}^V$ over a finite graph with strictly positive potentials, and suppose every pairwise potential is log-supermodular:

$$
\psi_{uv}(0,0)\,\psi_{uv}(1,1)\ \ge\ \psi_{uv}(0,1)\,\psi_{uv}(1,0)\quad\text{for all }uv\in E .
$$

Let $Z=\sum_x\prod_v\psi_v\prod_{uv}\psi_{uv}$ and $Z_B=\exp\big(-\min_{b}F_{\mathrm{Bethe}}(b)\big)$, the minimum taken over the local polytope. Then $Z_B\le Z$. The same bound holds for the Bethe value at any fixed point of loopy belief propagation.

## Expansion

By Vontobel's graph-cover characterization, $Z_B$ is the limit of the $k$-th roots of the average partition function over $k$-fold covers of the graph. For log-supermodular models, a correlation inequality of four-functions type shows that the partition function of every $k$-cover is at most $Z^k$, giving $Z_B\le Z$. A good expansion adds pages for graph covers, the graph-cover formula for the Bethe partition function, and the supermodularity inequality for products of covers.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition.md)
- [Loopy belief propagation fixed points are stationary points of the Bethe free energy](bp-fixed-points-are-bethe-stationary-points.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Loopy belief propagation fixed points are stationary points of the Bethe free energy](bp-fixed-points-are-bethe-stationary-points.md)

## Sources

- N. Ruozzi, *The Bethe partition function of log-supermodular graphical models*, Advances in Neural Information Processing Systems 25 (NIPS 2012), 2012. Section 3 (main theorem). [https://papers.nips.cc/paper/4649-the-bethe-partition-function-of-log-supermodular-graphical-models](https://papers.nips.cc/paper/4649-the-bethe-partition-function-of-log-supermodular-graphical-models)
