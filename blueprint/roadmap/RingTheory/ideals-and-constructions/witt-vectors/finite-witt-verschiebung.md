# Verschiebung between finite-length Witt groups

For a prime p, n≥0 and a commutative ring R, the additive homomorphism $V_n:W_{p,n}(R)→W_{p,n+1}(R)$ inserts a zero first coordinate and shifts each of the n source coordinates by one.

## Construction

Extend a finite record to a full Witt vector, apply the additive shift, and truncate to n+1 coordinates. The result depends only on the first n source coordinates. Surjectivity of source truncation and the full additive Verschiebung prove preservation of sums.

## Depends on

- [The additive Witt Verschiebung](witt-verschiebung-additive-map.md)
- [The first-n-coordinate Witt ring homomorphism](coefficients-and-truncation/witt-truncation-ring-homomorphism.md)

## Proof depends on

- [Surjectivity of Witt truncation](coefficients-and-truncation/witt-truncation-surjectivity.md)

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Verschiebung.lean), Full additive shift 109–117; finite coordinate factorization using Truncated.lean 287–297.
- Illusie, Complexe de de Rham-Witt et cohomologie cristalline, Annales scientifiques de l’E.N.S. 12 (1979), 501–661 — [source edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), Preliminary chapter 0, section 1.1 (1.1.5–1.1.10) and section 1.3; I, Proposition 1.6 and Lemma 1.7, pp. 545–546.
