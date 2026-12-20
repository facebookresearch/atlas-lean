# Shift sequences for a functor

For a category C with shifts indexed by an additive monoid M and shift functors Sₙ for n in M, and a functor F:C → A, a shift sequence gives functors Fₐ:C → A for a in M, an isomorphism F₀ ≅ F, and isomorphisms Fₐ(Sₙ(−)) ≅ Fₙ₊ₐ for all n,a in M. The comparison for n=0 is the canonical one; comparing first along n and then along m agrees, via the shift composition isomorphism, with comparing along m+n.

## Idea

Instead of fixing the literal composite of a shift with F, one can choose a convenient model in every degree. The coherence equations make these choices behave as one family.

## Statements

- [A functor with a shift sequence](a-functor-with-a-shift-sequence.md) — `CategoryTheory.Functor.ShiftSequence`.

## In Mathlib

- [Inducing a shift sequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/InducedShiftSequence.lean#L85 "CategoryTheory.Functor.ShiftSequence.induced")
