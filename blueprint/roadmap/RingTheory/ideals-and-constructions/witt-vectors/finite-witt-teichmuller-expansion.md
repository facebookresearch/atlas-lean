# Finite Teichmuller–Verschiebung expansion

For a prime p, r≥0, a commutative ring A and x∈W_p(A), $\rho_r(x)=\sum_{j=0}^{r-1}\rho_r(V^j[a_j])$, where a_j is coordinate j of x.

## Proof sketch

In universal rational polynomial coefficients, the ghost components of the sum are the first r Witt polynomials of x, so triangular ghost equations identify the first r coordinates. These are integral polynomial identities; inject the integer polynomial ring into the rational one and evaluate at the coefficients in A.

## Depends on

- [The additive Witt Verschiebung](witt-verschiebung-additive-map.md)
- [The multiplicative Teichmuller lift](witt-teichmuller-multiplicative-lift.md)
- [The first-n-coordinate Witt ring homomorphism](coefficients-and-truncation/witt-truncation-ring-homomorphism.md)

## Proof depends on

- [The Witt ghost homomorphism](coefficients-and-truncation/witt-ghost-ring-homomorphism.md)
- [The Witt homomorphism induced by a ring homomorphism](coefficients-and-truncation/witt-vector-ring-homomorphism.md)

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Verschiebung.lean), Ghost shift 39–67; Illusie preliminary chapter 0 formula 1.1.10, p. 506.
- Illusie, Complexe de de Rham-Witt et cohomologie cristalline, Annales scientifiques de l’E.N.S. 12 (1979), 501–661 — [source edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), Preliminary chapter 0, section 1.1 (1.1.5–1.1.10) and section 1.3; I, Proposition 1.6 and Lemma 1.7, pp. 545–546.
