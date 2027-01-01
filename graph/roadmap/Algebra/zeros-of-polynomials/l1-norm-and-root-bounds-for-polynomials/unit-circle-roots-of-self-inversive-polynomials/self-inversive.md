# Self-inversive polynomials

Let $P(z)=\sum_{k=0}^n a_k z^k$ be a complex polynomial of degree $n\ge1$. It is **self-inversive** if there is a single complex number $\omega$, with $|\omega|=1$, such that

$$P(z)=\omega z^n\overline{P(1/\overline z)}\qquad(z\ne0).$$

In coefficient form the condition is $a_{n-k}=\omega\overline{a_k}$ for every $0\le k\le n$. It uses both reversal and conjugation, with the same factor $\omega$ throughout.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [A polynomial over an integral domain has at most as many roots as its degree](../../card-roots-le-degree.md), for the equivalence of the two forms of the condition.

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, (1.1)–(1.3), p. 1.
- Mathlib, [`Polynomial.coeff_reverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L219), [`Polynomial.coeff_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Coeff.lean#L81) and [`Polynomial.eval₂_reverse_mul_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L330), for the coefficients and the values of a reversed polynomial with conjugated coefficients.
