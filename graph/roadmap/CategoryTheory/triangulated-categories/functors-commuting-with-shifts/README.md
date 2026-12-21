# Functors commuting with shifts

Let C and D have shifts indexed by an additive monoid A. A shift-commutation structure on F:C → D assigns, for each a, a natural isomorphism from first shifting by a and applying F to first applying F and shifting by a. At zero this is the comparison induced by the unit shifts. At a+b it is the composite of the two comparisons for a and b using the shift composition isomorphisms.

## Idea

Consider a shift by two written as two shifts by one. Coherence ensures that moving the functor past the shifts in two steps agrees with moving it past the combined shift.

## Statements

- [Commutation data for a functor and shifts](commutation-data-for-a-functor-and-shifts.md) — `CategoryTheory.Functor.CommShift`.

## In Mathlib

- [Compatibility of the unit and counit of an adjunction with shifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/Adjunction.lean#L202 "CategoryTheory.Adjunction.CommShift")
- [Commutation in two variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/CommShiftTwo.lean#L83 "CategoryTheory.Functor.CommShift₂")
