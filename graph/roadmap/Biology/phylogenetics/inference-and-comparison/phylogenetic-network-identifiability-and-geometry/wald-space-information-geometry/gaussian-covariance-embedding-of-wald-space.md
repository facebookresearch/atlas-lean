# Gaussian covariance embedding of wald space

On a forest $F$ with $N$ labelled leaves, let $Z(t)$ be the stationary Ornstein–Uhlenbeck process along the tree, $Z(t_2) \mid Z(t_1) = z \sim N\bigl(z e^{-\ell_{t_1 t_2}}, 1 - e^{-2\ell_{t_1 t_2}}\bigr)$ with $N(0, 1)$ marginals, independent across components. The leaf values are $N(0, S_F)$ with

$$S_F = \bigl(\exp(-\ell_{uv})\bigr)_{u,v=1}^{N},$$

where $\ell_{uv}$ is the path length between leaves $u$ and $v$ ($\ell_{uu} = 0$, and $\ell_{uv} = \infty$, i.e. $(S_F)_{uv} = 0$, for leaves in different components). Then:

1. $S_F$ is positive definite for every forest $F$ satisfying the three conditions that define [wald space](wald-space.md) (exactly $N$ labelled leaves, no unlabelled vertex of degree at most $2$, and no two leaves joined by a path of zero length);
2. $S_F$ depends only on the class $[F]$ under the BHV and boundary-at-infinity rules, and the map $[F] \mapsto S_F$ is injective on the quotient $\mathcal W_N$, hence embeds wald space in the cone $\mathcal{S}_N^+$ of positive definite matrices.

Pulling back the affine-invariant metric $\langle X, Y \rangle_S = \tfrac12 \operatorname{tr}(S^{-1} X S^{-1} Y)$, the Fisher metric of zero-mean Gaussians, gives an intrinsic metric on wald space that is finite between any two points (Theorem 5.1). This Gaussian Fisher metric is a different metric from the [Fisher metric of the two-state process](f-divergences-induce-the-fisher-metric-on-tree-space.md) on the same forests, which is a comparison here and not a prerequisite.

## Depends on

- [Leaf covariance and conditional variance for the two-state symmetric process](two-state-leaf-covariance-and-conditional-variance.md)
- [Wald space](wald-space.md)

## Sources

- M. K. Garba et al., *Information geometry for phylogenetic trees*, J. Math. Biol. 82 (2021), 19. <https://doi.org/10.1007/s00285-021-01553-x> (PMCID: PMC7884381) Section 4, Equations (4.1)–(4.2) and Theorem 4.1; Theorem 5.1.
