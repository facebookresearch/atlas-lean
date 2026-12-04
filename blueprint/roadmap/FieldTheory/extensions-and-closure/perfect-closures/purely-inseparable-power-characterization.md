# Power characterization of purely inseparable algebras

Let F be a field of characteristic exponent q, with q=1 in characteristic zero, and let A be a domain F-algebra. Then A is purely inseparable over F if and only if for every x in A some x^(q^n) lies in the image of F.

## Proof sketch

Contract the irreducible minimal polynomial by iterated characteristic-power substitution to a separable polynomial. The purely inseparable condition forces the resulting power into F. Conversely, the power condition gives separable degree one; a separable element then has minimal polynomial of degree one and lies in F.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean), isPurelyInseparable_iff_pow_mem200–220.
