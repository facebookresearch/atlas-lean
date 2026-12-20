# Faithful tropicalization of Berkovich curve skeletons

Every finite semistable skeleton $\Sigma$ of a smooth projective curve $X/K$ admits a closed embedding of a punctured affine open $U \subseteq X$ into a torus $\mathbb{G}_m^n$ whose tropicalization restricts to an isometry on $\Sigma$.

Let $(K, |\cdot|)$ be a complete algebraically closed nontrivially valued non-Archimedean field, let $X$ be a smooth proper connected curve over $K$, and let $\Gamma = \Sigma(X, \mathcal{X})$ be the metric skeleton of a semistable model $\mathcal{X}$ of $X$ over $K^\circ$ (or more generally any finite subgraph $\Gamma' \subset X^{\mathrm{an}}$).

**Theorem (Baker–Payne–Rabinoff).** There exists a nonempty affine open subset $U = X \setminus D \subseteq X$ and a closed immersion $\iota : U \hookrightarrow \mathbb{G}_{m,K}^n$ into a split algebraic torus such that the tropicalization map $\operatorname{trop}_\iota : U^{\mathrm{an}} \to \operatorname{Trop}(U, \iota) \subseteq \mathbb{R}^n$ restricts to an **isometry** (injective and preserving lattice edge lengths on every edge) from $\Gamma$ onto a closed subgraph of $\operatorname{Trop}(U, \iota)$, and $\operatorname{trop}_\iota$ factors through the Berkovich retraction on the complement of $D$.

Moreover, when $\mathcal{X}$ is a semistable model of $(X, D)$, the tropicalization of any coordinate function $x_i$ satisfies the slope formula, and one achieves unimodularity on each edge by choosing rational functions with prescribed unit slopes via Riemann–Roch on the special fiber.

## Depends on

- [Berkovich skeleton and strong deformation retraction for semistable curves](../formal-models-and-semistable-skeletons/skeletons-and-semistable-models/berkovich-skeleton-and-retraction-for-curves.md)
- [Tropicalization map from Berkovich analytification](tropicalization-map-from-berkovich-analytification.md)
- [Payne's inverse limit theorem for Berkovich analytifications](payne-inverse-limit-theorem.md)

## Proof depends on

- [Berkovich skeleton and strong deformation retraction for semistable curves](../formal-models-and-semistable-skeletons/skeletons-and-semistable-models/berkovich-skeleton-and-retraction-for-curves.md)
- [Non-Archimedean Poincaré–Lelong slope formula on curve skeletons](../formal-models-and-semistable-skeletons/skeletons-and-semistable-models/baker-payne-rabinoff-slope-formula.md)
- [Structure theorem and balancing condition for tropical varieties](structure-theorem-and-balancing-for-tropical-varieties.md)

## Sources

- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Theorem 5.20 and Theorem 5.22, pp. 96–98.
