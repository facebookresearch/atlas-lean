# The rank-one criterion for finite flat morphisms

Let $f \colon X \to Y$ be a finite flat morphism of schemes. For $y \in Y$, write
$\operatorname{rk}_y(f)$ for the rank of the stalk $(f_*\mathcal{O}_X)_y$ as a module over
$\mathcal{O}_{Y,y}$. Then $f$ is an isomorphism if and only if $\operatorname{rk}_y(f) = 1$
for every $y \in Y$, with the rank condition vacuous when $Y$ is empty.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/AlgebraicGeometry/Morphisms/FlatRank.lean`,
  `AlgebraicGeometry.Scheme.Hom.isIso_iff_finrank_eq` (lines 273–297).
