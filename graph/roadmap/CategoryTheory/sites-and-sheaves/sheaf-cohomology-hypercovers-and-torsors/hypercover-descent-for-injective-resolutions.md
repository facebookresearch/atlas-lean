# Hypercover descent for an injective resolution

Let $\mathcal C$ be a site with fibre products, $X$ an object and $F$ a sheaf
of abelian groups on $\mathcal C$. Choose an injective resolution
$F\to I^\bullet$ in abelian sheaves, with $I^q=0$ for $q<0$.

Let $K$ be a simplicial object in the category of families of arrows to $X$.
A map of families consists of a function between the index sets and a map over
$X$ from each source object to the corresponding target object. It is a covering
if the maps into each target component form a covering family of that component.
Require the following hypercover conditions:

- $K_0$ is a covering family of $X$.
- For every $m\ge 0$ the matching map
  $K_{m+1}\to(\operatorname{cosk}_m\operatorname{sk}_m K)_{m+1}$ is a covering
  of families. Here $\operatorname{sk}_m$ restricts to degrees at most $m$ and
  $\operatorname{cosk}_m$ is its right adjoint in the category of simplicial
  families over $X$.

Write $K_p=(V_{p,a}\to X)_{a\in A_p}$. Form the first-quadrant double complex

$$
B^{p,q}=\prod_{a\in A_p} I^q(V_{p,a}),\qquad p,q\ge 0.
$$

The horizontal differential $d_h$ is the alternating sum of pullbacks along
the face maps of $K$, beginning with sign $+1$ for face zero. The vertical
differential $d_v$ is induced by the resolution. Use
$\operatorname{Tot}^n B=\bigoplus_{p+q=n} B^{p,q}$ with differential
$d_h+(-1)^p d_v$ on $B^{p,q}$.

The augmentation

$$
I^\bullet(X)\longrightarrow \operatorname{Tot} B,
$$

which in degree $q$ restricts sections to the members of $K_0$ in the summand
$B^{0,q}$, is a quasi-isomorphism. In each degree $n\ge 0$ it identifies
$H^n(X,F)$, the $n$th right derived functor of sections over $X$ applied to $F$,
with $H^n(\operatorname{Tot} B)$.

## Depends on

- [Grothendieck topologies](../grothendieck-topologies-and-coverages/grothendieck-topology.md)
- [Formal coproducts](../../constructions-of-categories/the-category-of-formal-coproducts/statement.md), in the slice over $X$
- [The abelian category of sheaves](../sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md)
- [Injective resolutions](../../homological-algebra/resolutions-and-derived-functors/projective-and-injective-resolutions/injective-resolutions-as-augmented-complexes/statement.md)
- [Right derived functors](../../homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md)
- [Total complexes of nonnegative cochain bicomplexes](../../homological-algebra/first-quadrant-filtrations-and-totals/total-complexes-of-nonnegative-cochain-bicomplex/has-total-up-nat.md)

## Proof depends on

- [Resolution comparisons for sheaves and diagrams](sheaf-and-diagram-resolution-comparisons.md):
  hypercover acyclicity for injective sheaves and the row-resolution criterion
  for total complexes.
- [Convergence for degreewise bounded filtrations](../../homological-algebra/spectral-sequences/convergence-and-extensions.md)

## Sources

- Mathlib, [`CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Cech.lean#L52),
  for the horizontal complex of a presheaf evaluated on simplicial families.
- The Stacks Project authors, *The Stacks Project*, revision
  `c304430680067bbf297f5de395d173e0d2e42e3a` (2026), *Hypercoverings*, proof of
  [Lemma 25.5.3](https://stacks.math.columbia.edu/tag/01GY), the augmentation
  quasi-isomorphism and identification of total cohomology;
  [Lemma 25.5.2](https://stacks.math.columbia.edu/tag/01GW) for injective coefficients (not read; unverified).
- The Stacks Project authors, *The Stacks Project*, revision
  `c304430680067bbf297f5de395d173e0d2e42e3a` (2026), *Hypercoverings*,
  [Definition 25.2.1](https://stacks.math.columbia.edu/tag/01G0),
  [Definitions 25.3.1 and 25.3.3](https://stacks.math.columbia.edu/tag/01FZ)
  and the opening of [§25.5](https://stacks.math.columbia.edu/tag/01GU);
  *Simplicial Methods*, [Definition 14.12.1](https://stacks.math.columbia.edu/tag/0180),
  [Lemma 14.19.2](https://stacks.math.columbia.edu/tag/0183) and
  [§14.25](https://stacks.math.columbia.edu/tag/019H), definition of the cochain
  complex; *Homological Algebra*,
  [Definition 12.18.3](https://stacks.math.columbia.edu/tag/012Z) and
  [Lemma 12.25.4](https://stacks.math.columbia.edu/tag/0133) (not read; unverified).
