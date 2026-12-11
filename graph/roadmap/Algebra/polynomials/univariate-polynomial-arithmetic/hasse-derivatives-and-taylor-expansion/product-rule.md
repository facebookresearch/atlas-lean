# The product rule for Hasse differentiation

Fix a unital semiring $R$, polynomials $f,g\in R[X]$, and an integer $k\geq0$. Their product has order-$k$ Hasse derivative

$$
D_k(fg)=\sum_{i+j=k}(D_i f)(D_j g),
$$

where the sum ranges over ordered pairs of nonnegative integers. The factors in each summand occur in the same order as $f,g$; multiplication in $R$ need not commute.

## Sources

- Felix Fontein, *The Hasse derivative* (2009), Theorem, assertion 4.
- Elena Grigorescu (lecture) and Enver Aman (notes), *CS 860: Topics in Coding Theory*, Lecture 18 (2025), §4, Proposition 7(2), p. 3.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [proved here](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L212 "Polynomial.hasseDeriv_mul").
