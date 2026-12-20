# Local fullness of a functor

For a functor F:C → D and a topology K on D, local fullness tests every arrow f:F(U) → F(V). Form the sieve on U of maps h:W → U for which f ∘ F(h) is the image of a map W → V. Its pushforward along F must cover F(U) for K.

## Idea

Fullness would lift f at once. Here different pieces of a cover can carry different lifts. Local faithfulness is the companion uniqueness test: for parallel maps with equal images, the sieve on which the maps agree must push forward to a cover.

## Statements

- [Local fullness of a functor](statement.md) — `CategoryTheory.Functor.IsLocallyFull`.

## In Mathlib

- [The companion local faithfulness condition tests equality after a covering refinement — `CategoryTheory.Functor.IsLocallyFaithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/LocallyFullyFaithful.lean#L92 "CategoryTheory.Functor.IsLocallyFaithful")
