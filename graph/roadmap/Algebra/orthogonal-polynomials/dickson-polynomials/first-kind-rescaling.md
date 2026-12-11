# Rescaling the first-kind Chebyshev polynomial gives the first-kind Dickson polynomial

Assume that $2$ is invertible in a commutative ring $R$ with identity. Let $T_n$ be the classical first-kind Chebyshev polynomial, normalized by $T_0=1$ and $T_1=X$. For every $n\in\mathbb N$ the first-kind Dickson polynomial at parameter one is

$$D^{(1)}_n(X;1)=2T_n(2^{-1}X)\quad\text{in }R[X].$$

## Remarks

- [Dickson polynomials with a kind and a parameter](recurrence.md)
- [Trace formula for the monic Chebyshev polynomials](../kassel-reutenauer-polynomials/chebyshev-c-eq-trace-pow.md)

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §9, p. 22, (44), for the integer-polynomial identity with doubled input. Here the input is rescaled in a ring in which two is a unit.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.dickson_one_one_eq_chebyshev_T](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Dickson.lean#L152 "Polynomial.dickson_one_one_eq_chebyshev_T").
