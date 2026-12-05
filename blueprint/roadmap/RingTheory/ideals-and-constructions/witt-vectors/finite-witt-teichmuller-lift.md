# The finite-length Teichmuller lift

For a prime p, n≥0 and a commutative ring R, the canonical multiplicative lift $R→W_{p,n}(R)$ is the composition of the full Teichmuller lift with length-n truncation. For n>0 its coefficient record is (a,0,...,0); for n=0 it is the unique record.

## Construction

Compose the multiplicative monoid homomorphism with the multiplicative homomorphism underlying the truncation ring map. This proves preservation of one and products and supplies the explicit finite-coordinate formula.

## Depends on

- [The multiplicative Teichmuller lift](witt-teichmuller-multiplicative-lift.md)
- [The first-n-coordinate Witt ring homomorphism](coefficients-and-truncation/witt-truncation-ring-homomorphism.md)

## Proof depends on

- [The finite-length Witt-vector ring structure](coefficients-and-truncation/truncated-witt-commutative-ring.md)

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Teichmuller.lean), teichmuller 92–104; truncation in Truncated.lean 287–292.
- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean), WittVector.truncate 287–292.
- Illusie, Complexe de de Rham-Witt et cohomologie cristalline, Annales scientifiques de l’E.N.S. 12 (1979), 501–661 — [source edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), Preliminary chapter 0, section 1.1 (1.1.5–1.1.10) and section 1.3; I, Proposition 1.6 and Lemma 1.7, pp. 545–546.
