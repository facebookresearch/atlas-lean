# Rational maps of schemes

For schemes $X$ and $Y$, a rational map from $X$ to $Y$ is an equivalence class of pairs $(U,f)$, where $U$ is a dense open subscheme of $X$ and $f:U→Y$ is a morphism. Two pairs are equivalent if their restrictions agree as scheme morphisms on some dense open of $X$ contained in both domains. The source $X$ may be the empty scheme.

## Idea

Shrinking the domain of a representative to a dense open does not change the rational map. To compare representatives, it suffices to find one dense open where their restrictions agree; agreement on their entire intersection is not required.

## Statements

- [Rational maps as classes of partial maps](rational-maps-as-classes-of-partial-maps.md) — `AlgebraicGeometry.Scheme.RationalMap`.

## In Mathlib

- [Dominance of a rational map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Birational/Dominant.lean#L72 "AlgebraicGeometry.Scheme.RationalMap.IsDominant")
- [If the source is preirreducible and the intermediate scheme nonempty, a dominant first rational map can be followed by any second rational map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Birational/Composition.lean#L154 "AlgebraicGeometry.Scheme.RationalMap.comp")
