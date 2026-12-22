# Pigeonhole principle

For a function between finite types, if the domain has more elements than the codomain, two distinct elements of the domain have equal images.

## Idea

If every fibre had at most one element, counting the nonempty fibres would give at most the size of the codomain.

## Statements

- [A map to a smaller finite set has a collision](a-map-to-a-smaller-finite-set-has-a-collision.md) (`Fintype.exists_ne_map_eq_of_card_lt`)

## In Mathlib

- [`Fintype.exists_card_fiber_le_of_card_le_nsmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Pigeonhole.lean#L437 "Fintype.exists_card_fiber_le_of_card_le_nsmul") — Bounding the size of a small fibre by averaging.
- [`Fin.le_of_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fin/Pigeonhole.lean#L30 "Fin.le_of_injective") — Comparing the lengths of finite ordinals by an injective map.
