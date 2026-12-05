# Witt Frobenius over characteristic-p coefficients

For a prime p and a commutative ring R of characteristic p, Witt Frobenius equals the Witt ring map induced by the Frobenius of R. Its coefficients are a_i↦a_i^p.

## Proof sketch

Reduce each integral Frobenius polynomial modulo p, where it is X_i^p, and evaluate in R. Equality with the coefficientwise Witt map follows by coordinate extensionality.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Frobenius.lean), coeff_frobenius_charP 255–269 and frobenius_eq_map_frobenius 270–272.
