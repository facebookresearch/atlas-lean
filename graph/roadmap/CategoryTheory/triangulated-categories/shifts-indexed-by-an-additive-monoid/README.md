# Shifts indexed by an additive monoid

A shift of a category C indexed by an additive monoid A is a monoidal functor from the discrete monoidal category on A to the endofunctors of C under composition. It gives a functor S(a) for every a, a natural isomorphism from S(0) to the identity, and isomorphisms from S(a+b) to S(a) followed by S(b), satisfying the unit and associativity coherence equations.

## Idea

An example is the integer shift of a cochain complex: shifting by one twice and shifting by two put the same term in each degree. The comparison isomorphisms allow this bookkeeping even when the constructions are not literally equal.

## Statements

- [A coherent action by shift functors](a-coherent-action-by-shift-functors.md) — `CategoryTheory.HasShift`.

## In Mathlib

- [Inducing a shift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/Induced.lean#L96 "CategoryTheory.HasShift.induced")
- [Opposite shifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/Opposite.lean#L81 "CategoryTheory.OppositeShift")
- [Pulling back the indexing monoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/Pullback.lean#L46 "CategoryTheory.PullbackShift")
- [Twisting shift coherence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/Twist.lean#L31 "CategoryTheory.TwistShiftData")
- [Linearity of shifts after localization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/Linear.lean#L32 "CategoryTheory.Shift.linear_of_localization")
- [Compatibility of localization with shifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/Localization.lean#L39 "CategoryTheory.MorphismProperty.IsCompatibleWithShift")
- [Compatibility of quotient relations with shifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/Quotient.lean#L37 "HomRel.IsCompatibleWithShift")
