# Source-local closure of a morphism property

Let $K$ be a precoverage on a category, specifying covering families of arrows into its objects, and let $P$ be a property of arrows. Its source-local closure is the least arrow class $Q$ containing $P$, invariant under isomorphisms of arrows, with this rule: for every arrow $f:X\to Y$ and every $K$-covering presieve on $X$, one has $Q(f)$ if and only if $Q(f\circ u)$ for every arrow $u$ in that presieve. A presieve is a family of arrows with common target, not required to be closed under precomposition.

## Idea

Starting with local models such as open immersions, this construction allows maps assembled from those models on a source cover. It does not require one model to describe the entire source at once.

## Statements

- [Source-local closure of a morphism property: definition](statement.md) (`CategoryTheory.MorphismProperty.sourceLocalClosure`)

## In Mathlib

- [Local properties of morphisms and local closure (`IsLocalAtSource`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Local.lean#L155 "CategoryTheory.MorphismProperty.IsLocalAtSource")
