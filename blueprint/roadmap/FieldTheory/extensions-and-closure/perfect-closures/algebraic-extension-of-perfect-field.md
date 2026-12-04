# Algebraic extensions of perfect fields are perfect

If L/k is an algebraic extension and k is a perfect field, then L is perfect.

## Proof sketch

For an irreducible polynomial over L, descend its finitely many algebraic coefficients and use the source polynomial divisibility theorem: it divides the image of an irreducible polynomial over k. That image is separable, and separability passes to divisors.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Perfect.lean), Algebra.IsAlgebraic.perfectField342–345, with Algebra.IsAlgebraic.isSeparable_of_perfectField336–339.
