# The finite-length Witt homomorphism induced by a ring map

For a prime p, n≥0 and a ring homomorphism f:R→S between commutative rings, $W_{p,n}(f):W_{p,n}(R)→W_{p,n}(S)$ is the coefficientwise ring homomorphism. It is uniquely characterized by $W_{p,n}(f)∘rho_n=rho_n∘W_p(f)$.

## Construction

The full Witt ring map sends the kernel of length-n truncation into the corresponding target kernel, since zero coefficients map to zero. Factor the target-truncation composite through the surjective source truncation. Its coordinate formula is coefficientwise f, and uniqueness follows from surjectivity.

## Depends on

- [The Witt homomorphism induced by a ring homomorphism](coefficients-and-truncation/witt-vector-ring-homomorphism.md)
- [The first-n-coordinate Witt ring homomorphism](coefficients-and-truncation/witt-truncation-ring-homomorphism.md)

## Proof depends on

- [Surjectivity of Witt truncation](coefficients-and-truncation/witt-truncation-surjectivity.md)
- [The finite-length Witt-vector ring structure](coefficients-and-truncation/truncated-witt-commutative-ring.md)

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Basic.lean), WittVector.map 252–257; first-n-coordinate factorization in Truncated.lean 287–297.
- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean), WittVector.truncate 287–297; kernel-of-truncation coordinate criterion 306–314.
- Illusie, Complexe de de Rham-Witt et cohomologie cristalline, Annales scientifiques de l’E.N.S. 12 (1979), 501–661 — [source edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), Preliminary chapter 0, section 1.1 (1.1.5–1.1.10) and section 1.3; I, Proposition 1.6 and Lemma 1.7, pp. 545–546.
