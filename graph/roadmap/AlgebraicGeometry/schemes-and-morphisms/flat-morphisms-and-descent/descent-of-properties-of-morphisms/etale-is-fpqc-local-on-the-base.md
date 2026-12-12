# Being étale is fpqc local on the base

Let $f \colon X \to Y$ be a morphism of schemes and $\{g_i \colon Y_i \to Y\}_{i \in I}$ an fpqc
covering of $Y$: each $g_i$ is flat, and every affine open of $Y$ is the union of the images of
finitely many affine opens of the $Y_i$. Write $f_i \colon Y_i \times_Y X \to Y_i$ for the base
change of $f$ along $g_i$. Then $f$ is étale if and only if every $f_i$ is étale.

## Remarks

Mathlib's instance
`AlgebraicGeometry.instDescendsAlongSchemeEtaleMinMorphismPropertySurjectiveFlatQuasiCompact` says
that étale morphisms descend along a single surjective, flat, quasi-compact morphism; this page,
stated for fpqc coverings, does not claim that the two statements are the same.

## Depends on

- [Étale morphisms of schemes](../../etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md), for étale morphisms
- [Flat morphisms of schemes](../flat-morphism-of-schemes.md), for fpqc coverings

## Sources

- The Stacks Project, Lemma 35.23.31 (Tag 02VN), <https://stacks.math.columbia.edu/tag/02VN>: the
  property of being étale is fpqc local on the base.
