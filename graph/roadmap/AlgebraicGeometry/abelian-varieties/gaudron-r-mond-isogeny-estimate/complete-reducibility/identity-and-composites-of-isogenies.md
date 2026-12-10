# Identity and composites of isogenies

Let $S$ be a scheme and $A$, $B$, $C$
[abelian schemes](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
over $S$. The identity $\mathrm{id}_A \colon A \to A$ is an [isogeny](../is-isogeny.md), and if
$f \colon A \to B$ and $g \colon B \to C$ are isogenies, then so is $g \circ f \colon A \to C$. Here
an isogeny is a homomorphism of group schemes over $S$ whose underlying morphism of schemes is
finite, flat and surjective.

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md),
  for abelian schemes over $S$
- [Isogeny of abelian schemes](../is-isogeny.md), for isogenies

## Sources

- Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the revision this repository pins.
  Homomorphisms of monoid objects:
  [`CategoryTheory.instIsMonHomId`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Mon.lean#L220 "CategoryTheory.instIsMonHomId")
  (identity) and
  [`CategoryTheory.instIsMonHomComp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Mon.lean#L223 "CategoryTheory.instIsMonHomComp")
  (composite), `Mathlib/CategoryTheory/Monoidal/Mon.lean`, lines 220 and 223. Finite, flat and
  surjective morphisms contain the identities and are stable under composition:
  [`AlgebraicGeometry.IsFinite.instIsMultiplicativeScheme`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Finite.lean#L69 "AlgebraicGeometry.IsFinite.instIsMultiplicativeScheme")
  (`Mathlib/AlgebraicGeometry/Morphisms/Finite.lean`, line 69),
  [`AlgebraicGeometry.Flat.instIsMultiplicativeScheme`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Flat.lean#L75 "AlgebraicGeometry.Flat.instIsMultiplicativeScheme")
  (`Mathlib/AlgebraicGeometry/Morphisms/Flat.lean`, line 75) and
  [`AlgebraicGeometry.instIsMultiplicativeSchemeSurjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/UnderlyingMap.lean#L80 "AlgebraicGeometry.instIsMultiplicativeSchemeSurjective")
  (`Mathlib/AlgebraicGeometry/Morphisms/UnderlyingMap.lean`, line 80). Underlying morphisms over
  $S$:
  [`CategoryTheory.Over.id_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Basic.lean#L90 "CategoryTheory.Over.id_left")
  and
  [`CategoryTheory.Over.comp_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Basic.lean#L94 "CategoryTheory.Over.comp_left")
  (`Mathlib/CategoryTheory/Comma/Over/Basic.lean`, lines 90 and 94).
