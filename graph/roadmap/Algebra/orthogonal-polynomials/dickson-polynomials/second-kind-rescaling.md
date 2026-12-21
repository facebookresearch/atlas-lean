# Rescaling the second-kind Chebyshev polynomial gives the second-kind Dickson polynomial

Let $R$ be a commutative ring with identity in which $2$ has a multiplicative inverse. With the second-kind Chebyshev normalization $U_0=1$, $U_1=2X$, every $n\in\mathbb N$ satisfies

$$D^{(2)}_n(X;1)=U_n(2^{-1}X)\quad\text{in }R[X].$$

There is no factor of two multiplying the output in this normalization.

## Remarks

- [Dickson polynomials with a kind and a parameter](recurrence.md)
- [Coefficients of the Chebyshev polynomials of the second kind](../chebyshev-polynomials-of-the-second-kind/chebyshev-u-coeff-eq-binomial-sum.md)

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §9, p. 22, recurrences and (44), for the integer-polynomial identity with doubled input. The pinned theorem uses the inverse of two.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.dickson_two_one_eq_chebyshev_U](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Dickson.lean#L172 "Polynomial.dickson_two_one_eq_chebyshev_U").
