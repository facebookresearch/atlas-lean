# Confidence sets for persistence diagrams via subsampling and bootstrap

Under standard volume-regularity assumptions on a compact support $M \subset \mathbb{R}^D$, subsampling and empirical-bootstrap quantiles of the Hausdorff distance yield asymptotically valid $(1 - \alpha)$-confidence bands for persistence diagrams in bottleneck distance.

Let $P$ be a Borel probability distribution supported on a compact set $M \subset \mathbb{R}^D$ satisfying the $(a, b)$-standard volume condition $P(B(x, r)) \ge \min(a r^b, 1)$ for all $x \in M$ and $r \in (0, r_0]$. Given an i.i.d. sample $S_n = \{X_1, \dots, X_n\} \sim P^n$, let $\widehat{\mathrm{Dgm}}_n$ be the persistence diagram of the distance function $d_{S_n}$ (equivalently the [ambient Čech filtration](../persistence-stability-and-filtrations/ambient-cech-complex.md) of $S_n$) and $\mathrm{Dgm}(M)$ the persistence diagram of $d_M$. For a target miscoverage level $\alpha \in (0, 1)$, let $\hat{c}_n(\alpha)$ be the $(1 - \alpha)$-quantile of the subsampling distribution (with subsample size $b_n \to \infty$, $b_n = o(n / \log n)$) or of the empirical bootstrap distribution of $d_H(S_n^*, S_n)$. Then the bottleneck ball

$$\mathcal{C}_n = \bigl\{D : d_B(D, \widehat{\mathrm{Dgm}}_n) \le 2\,\hat{c}_n(\alpha)\bigr\}$$

(with the factor $2$ for subsampling and $1$ for direct distance-function bootstrap under the regularity hypotheses of Fasy et al., 2014) is an asymptotically valid $(1 - \alpha)$-confidence set:

$$\liminf_{n \to \infty} \mathbb{P}\bigl(\mathrm{Dgm}(M) \in \mathcal{C}_n\bigr) \ge 1 - \alpha.$$

Consequently, every bar of $\widehat{\mathrm{Dgm}}_n$ at $L_\infty$-distance strictly greater than $2\hat{c}_n(\alpha)$ from the diagonal corresponds to a genuine homological feature of $M$ with asymptotic probability at least $1 - \alpha$.

## Depends on

- [Ambient Čech complex of a point set in Euclidean space](../persistence-stability-and-filtrations/ambient-cech-complex.md)
- [Bottleneck distance between barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)
- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)
- [DTM support approximation and Wasserstein contamination stability](dtm-support-approximation-and-outlier-robustness.md)

## Proof depends on

- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)
- [Gromov–Hausdorff bottleneck stability of Vietoris–Rips and Čech persistence](../persistence-stability-and-filtrations/gromov-hausdorff-bottleneck-stability.md)

## Expansion

To break this umbrella statistical-inference result down into formalizable leaves, expand the following prerequisites:
1. Hausdorff-distance convergence rate of an i.i.d. sample $S_n$ to an $(a, b)$-standard compact set $M \subset \mathbb{R}^D$ ($d_H(S_n, M) = O_P((\log n / n)^{1/b})$).
2. Politis–Romano subsampling validity lemma for the Hausdorff distance functional $d_H(S_{b_n}, S_n)$ when $b_n \to \infty$ and $b_n / (n / \log n) \to 0$.
3. Empirical-bootstrap quantile consistency for $d_H(S_n^*, S_n)$ and for smoothed DTM / kernel density estimator persistence diagrams.
4. Translation from Hausdorff or $L^\infty$ function-estimation confidence bands to bottleneck-distance confidence sets via sublevel-set stability.

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [Confidence sets for persistence diagrams](https://doi.org/10.1214/14-AOS1252), *The Annals of Statistics* 42 (2014), 2301–2339, Theorems 4, 8, and 10 (Theorem 3 in the arXiv version for subsampling).
- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [Robust topological inference: distance to a measure and kernel distance](https://www.jmlr.org/papers/v18/15-484.html), *Journal of Machine Learning Research* 18(159) (2017), 1–40, §4.
