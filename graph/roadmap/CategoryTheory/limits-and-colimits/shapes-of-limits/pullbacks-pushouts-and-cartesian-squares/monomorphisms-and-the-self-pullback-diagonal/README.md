# Monomorphisms and the self-pullback diagonal

Let f:X → Y be a morphism for which the pullback of f along itself exists. The diagonal X → X ×ᵧ X, whose composites with both projections are the identity of X, is an isomorphism if and only if f is a monomorphism.

## Idea

The self-pullback tests two maps whose composites with f coincide. When f is monic they were already equal, so a single map into its domain carries all of the information.

## Statements

- [When the diagonal is invertible](when-the-diagonal-is-invertible.md) — `CategoryTheory.Limits.pullback.isIso_diagonal_iff`.

## In Mathlib

- [Preservation of monomorphisms from pullback preservation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Constructions/EpiMono.lean#L31 "CategoryTheory.preserves_mono_of_preservesLimit")
- [The equality-of-projections test for monicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/EpiMono.lean#L42 "CategoryTheory.mono_iff_fst_eq_snd")
- [Monomorphisms after pullback](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Mono.lean#L50 "CategoryTheory.Limits.PullbackCone.mono_snd_of_is_pullback_of_mono")
