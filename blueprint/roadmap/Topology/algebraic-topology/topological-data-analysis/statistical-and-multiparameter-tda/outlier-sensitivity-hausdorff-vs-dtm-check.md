# Hypothesis-removal check: outlier jump in Hausdorff persistence versus DTM stability

Adding a single outlier $q$ at distance $R \ge 2$ from the unit square $X$ makes the Hausdorff distance jump by $R$ and the plain ambient Čech and Vietoris–Rips $H_0$ bottleneck distances jump by $R/4$ and $R/2$, whereas DTM stability bounds the perturbation via $m_0^{-1/2} W_2$ and $(a, 2)$-standard approximation at scale $O(\sqrt{m_0})$.

Let $X = \{(0,0), (1,0), (1,1), (0,1)\} \subset \mathbb{R}^2$ be the unit square and let $q = (1 + R, 0)$ with $R \ge 2$, so $d_2(q, X) = R$. Put $X_R = X \cup \{q\}$.

**Failure of plain Hausdorff / Čech / Vietoris–Rips persistence.** The Hausdorff distance jumps to $d_H(X, X_R) = R$. In the Vietoris–Rips filtration, the four vertices of $X$ merge at $r = 1$ while $q$ remains isolated until $r = R$, producing the extra $H_0$ bar $[0, R)$. Because $R \ge 2$, matching $[0, R)$ to the diagonal costs $R/2 \le R - 1$ (cheaper than swapping with a $[0, 1)$ bar), so

$$d_B\bigl(\mathrm{Dgm}_0(\mathrm{VR}(X)), \mathrm{Dgm}_0(\mathrm{VR}(X_R))\bigr) = \frac{R}{2}.$$

(For $\sqrt{2} < R < 2$, the optimal matching swaps $[0, R)$ with a $[0, 1)$ bar and gives $\max(R - 1, 1/2)$.) Similarly, for the [ambient Čech filtration](../persistence-stability-and-filtrations/ambient-cech-complex.md) $\check{C}^{\mathrm{amb}}_r$ (closed balls of radius $r$ in $\mathbb{R}^2$), $q$ merges at $r = R/2$, producing the extra $H_0$ bar $[0, R/2)$ and $d_B(\mathrm{Dgm}_0(\check{C}^{\mathrm{amb}}(X)), \mathrm{Dgm}_0(\check{C}^{\mathrm{amb}}(X_R))) = R/4$ for all $R \ge 2$. Thus a single outlier causes a $\Theta(R)$ jump in plain persistence.

**Stability under distance-to-a-measure (DTM).** Replace the unweighted point cloud by a probability measure $\mu$ supported on $X$ (or on a $2$-dimensional neighborhood of $X$ satisfying the $(a, 2)$-standard condition) contaminated to $\tilde{\mu} = (1 - \varepsilon)\mu + \varepsilon\delta_q$. By [DTM support approximation and Wasserstein contamination stability](dtm-support-approximation-and-outlier-robustness.md):

- For clean $(a, 2)$-standard $\mu$ supported on $K$, $\|d_{\mu, m_0} - d_K\|_\infty \le \sqrt{m_0 / a} = O(\sqrt{m_0})$ (Chazal–Cohen-Steiner–Mérigot 2011, Corollary 3.6);
- Under outlier contamination with $\varepsilon R^2 \le c\, m_0^2$, $W_2(\mu, \tilde{\mu}) \le \sqrt{\varepsilon}(R + \sqrt{2})$, so [DTM Wasserstein stability](dtm-wasserstein-stability.md) bounds the sublevel-set persistence diagram shift by

$$d_B\bigl(\mathrm{Dgm}_k(d_{\mu, m_0}), \mathrm{Dgm}_k(d_{\tilde{\mu}, m_0})\bigr) \le \frac{W_2(\mu, \tilde{\mu})}{\sqrt{m_0}} = O(\sqrt{m_0}),$$

eliminating the uncontrolled $\Theta(R)$ sensitivity of plain Hausdorff/Čech/Vietoris–Rips persistence to low-mass outliers.

## Depends on

- [Ambient Čech complex of a point set in Euclidean space](../persistence-stability-and-filtrations/ambient-cech-complex.md)
- [Worked capstone: unit square Vietoris–Rips persistence and stability](../persistence-stability-and-filtrations/unit-square-vietoris-rips-capstone.md)
- [Distance-to-a-measure function](distance-to-a-measure.md)
- [Wasserstein stability of distance-to-a-measure persistence](dtm-wasserstein-stability.md)
- [DTM support approximation and Wasserstein contamination stability](dtm-support-approximation-and-outlier-robustness.md)

## Proof depends on

- [Worked capstone: unit square Vietoris–Rips persistence and stability](../persistence-stability-and-filtrations/unit-square-vietoris-rips-capstone.md)
- [Wasserstein stability of distance-to-a-measure persistence](dtm-wasserstein-stability.md)
- [DTM support approximation and Wasserstein contamination stability](dtm-support-approximation-and-outlier-robustness.md)

## Sources

- F. Chazal, D. Cohen-Steiner, and Q. Mérigot, [Geometric inference for probability measures](https://doi.org/10.1007/s10208-011-9098-0), *Foundations of Computational Mathematics* 11 (2011), 733–751, Theorem 3.5, Corollary 3.6, and §4.3.
- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [Robust topological inference: distance to a measure and kernel distance](https://www.jmlr.org/papers/v18/15-484.html), *Journal of Machine Learning Research* 18(159) (2017), 1–40, §2.2, Theorem 3, and Lemma 4.
