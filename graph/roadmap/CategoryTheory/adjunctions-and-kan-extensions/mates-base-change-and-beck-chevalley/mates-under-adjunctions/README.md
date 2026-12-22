# Mates under adjunctions

Let L₁:C → D and L₂:E → B have right adjoints R₁ and R₂ respectively. For G:C → E and H:D → B, natural transformations L₂ ∘ G ⇒ H ∘ L₁ are in bijection with natural transformations G ∘ R₁ ⇒ R₂ ∘ H.

## Idea

The correspondence changes which side of a square carries the adjoints. A mate is always defined, but moving around the square need not preserve invertibility of its two-cell.

## Statements

- [Mates under adjunctions](statement.md) — `CategoryTheory.mateEquiv`.

## In Mathlib

- [The comparison for a composite of left adjoints — `CategoryTheory.Adjunction.leftAdjointCompIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/CompositionIso.lean#L71 "CategoryTheory.Adjunction.leftAdjointCompIso")
