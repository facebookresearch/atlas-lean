# Wasserstein stability of distance-to-a-measure persistence

The distance-to-a-measure function is Lipschitz with constant $m_0^{-1/2}$ from the $2$-Wasserstein space of probability measures to $L^\infty(\mathbb{R}^d)$, yielding direct bottleneck stability for its sublevel-set persistence diagrams.

Let $\mu$ and $\nu$ be Borel probability measures on $\mathbb{R}^d$ ($d \ge 1$) with finite second moments, and let $m_0 \in (0, 1]$. Then the [distance-to-a-measure functions](distance-to-a-measure.md) $d_{\mu, m_0}$ and $d_{\nu, m_0}$ satisfy

$$\|d_{\mu, m_0} - d_{\nu, m_0}\|_\infty = \sup_{x \in \mathbb{R}^d} \bigl|d_{\mu, m_0}(x) - d_{\nu, m_0}(x)\bigr| \le \frac{1}{\sqrt{m_0}}\, W_2(\mu, \nu),$$

where $W_2(\mu, \nu)$ is the $2$-Wasserstein distance with respect to the Euclidean metric. Consequently, whenever the sublevel-set persistence modules of $d_{\mu, m_0}$ and $d_{\nu, m_0}$ are q-tame (which holds for every compactly supported probability measure $\mu$ on $\mathbb{R}^d$ and in particular for every finite empirical measure), [sublevel-set bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md) gives for every homological degree $k \ge 0$

$$d_B\bigl(\mathrm{Dgm}_k(d_{\mu, m_0}), \mathrm{Dgm}_k(d_{\nu, m_0})\bigr) \le \frac{1}{\sqrt{m_0}}\, W_2(\mu, \nu).$$

## Depends on

- [Distance-to-a-measure function](distance-to-a-measure.md)
- [Wasserstein distance as an infimum over couplings](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md)
- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)

## Proof depends on

- [Distance-to-a-measure function](distance-to-a-measure.md)
- [Monge–Kantorovich existence theorem](../../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/monge-kantorovich-exists.md)
- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)

## Sources

- F. Chazal, D. Cohen-Steiner, and Q. Mérigot, [Geometric inference for probability measures](https://doi.org/10.1007/s10208-011-9098-0), *Foundations of Computational Mathematics* 11 (2011), 733–751, Theorem 3.5 (p. 740) and §4.3.
- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [Robust topological inference: distance to a measure and kernel distance](https://www.jmlr.org/papers/v18/15-484.html), *Journal of Machine Learning Research* 18(159) (2017), 1–40, §2.2 and Theorem 3.
