# Lifting against a pushout product

In a closed monoidal category with pushouts and pullbacks, let $f,g,h$ be arrows. The pushout product of $f$ and $g$ has the left lifting property against $h$ if and only if $g$ has the left lifting property against the pullback hom formed from $f$ and $h$. No braiding is assumed.

## Idea

The tensor–hom adjunction transfers the diagonal filler to the other side. The pushout in the source and the pullback in the target encode exactly the two boundary conditions.

## Statements

- [Lifting against a pushout product](statement.md) (`CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_iff`)

## In Mathlib

- [The two-variable adjunction transfers lifting problems between its pushout and pullback comparison arrows](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LiftingProperties/ParametrizedAdjunction.lean#L158 "CategoryTheory.ParametrizedAdjunction.hasLiftingProperty_iff")
