# The product rule for Hasse differentiation

Fix a unital semiring $R$, polynomials $f,g\in R[X]$, and an integer $k\geq0$. Their product has order-$k$ Hasse derivative

$$
D_k(fg)=\sum_{i+j=k}(D_i f)(D_j g),
$$

where the sum ranges over ordered pairs of nonnegative integers. The factors in each summand occur in the same order as $f,g$; multiplication in $R$ need not commute.

## Sources

- Felix Fontein, [*The Hasse derivative*](https://math.fontein.de/2009/08/12/the-hasse-derivative/), 12 August 2009, Theorem, assertion 4 (two-factor formula), for polynomials over a ring. (not read; unverified)
- Elena Grigorescu (lecture), Enver Aman (notes), [*CS 860: Topics in Coding Theory, Lecture 18*](https://cs.uwaterloo.ca/~elena-g/CS860-FT25/lec18.pdf), 10 November 2025, §4, Proposition 7(2), p. 3, for polynomials over a finite field, specialized to one variable. The statement here allows noncommutative semirings as well.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.hasseDeriv_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L212 "Polynomial.hasseDeriv_mul").
