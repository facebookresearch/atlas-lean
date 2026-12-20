# Every f-divergence induces the Fisher information metric on tree space

Fix a fully resolved topology on $N$ leaves with edge lengths $\ell \in \mathbb{R}_{>0}^{2N-3}$, and let $p_\ell(s)$, $s \in \{0, 1\}^N$, be the distribution of leaf characters under the [two-state symmetric process](two-state-leaf-covariance-and-conditional-variance.md). The Fisher information metric is

$$g_{ij}(\ell) = \sum_{s \in \{0,1\}^N} p_\ell(s)\, \partial_i \log p_\ell(s)\, \partial_j \log p_\ell(s).$$

For a convex $f$ with $f(1) = 0$, the $f$-divergence is $D_f(p; q) = \sum_s q(s) f\bigl(p(s)/q(s)\bigr)$. If $f$ is twice differentiable at $1$ with $f''(1) > 0$, then as the perturbation $\delta$ of the edge lengths tends to $0$

$$\sum_{i,j} \delta_i\, g_{ij}(\ell)\, \delta_j = \frac{2}{f''(1)}\, D_f\bigl(p_{\ell+\delta}; p_\ell\bigr) + o(|\delta|^2).$$

If moreover $f$ is three times continuously differentiable near $1$, the remainder is $O(|\delta|^3)$, as in Lemma 3.1 of the source.

Let $\mathcal W_N$ be [wald space](wald-space.md), the quotient of the forests on $N$ labelled leaves by its BHV and boundary-at-infinity rules, which the map $[F] \mapsto p_F$ [embeds](leaf-law-determines-wald-space-class.md) in the distributions on $\{0,1\}^N$. Suppose in addition (Theorem 3.1 of the source) that $d$ and $d'$ are square roots of an $f$- and an $f'$-divergence and are themselves **metrics** on the distributions of characters, as the Hellinger and Jensen–Shannon metrics are; the square root of the Kullback–Leibler divergence is not, since it is not even symmetric. Then the intrinsic (path-length) metrics $d^*$ and $d'^*$ that they induce on $\mathcal W_N$ are finite and satisfy $d^* = c\, d'^*$ for a constant $c > 0$, and distance-realizing paths solve the geodesic equation of $g$ inside each maximal orthant.

## Depends on

- [Leaf covariance and conditional variance for the two-state symmetric process](two-state-leaf-covariance-and-conditional-variance.md)
- [Wald space](wald-space.md)

## Proof depends on

- [The leaf law determines the wald-space class](leaf-law-determines-wald-space-class.md)

## Sources

- M. K. Garba et al., *Information geometry for phylogenetic trees*, J. Math. Biol. 82 (2021), 19. <https://doi.org/10.1007/s00285-021-01553-x> (PMCID: PMC7884381) Section 3, Equations (3.1) and (3.3), Lemma 3.1 and Theorem 3.1.
