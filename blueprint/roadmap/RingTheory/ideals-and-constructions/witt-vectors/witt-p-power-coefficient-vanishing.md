# The vanishing coefficients of p-powers in Witt vectors

For a prime p and a commutative ring R of characteristic p, coefficient j of p^i in W_p(R) is zero whenever j≠i.

## Proof sketch

Induct on i using F∘V=p, the characteristic-p coefficient formula for F, and the shift formula for V. The zeroth coordinate vanishes at each positive step, and the other coordinates reduce to the preceding case.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Identities.lean), coeff_p_pow_eq_zero 64–72.
