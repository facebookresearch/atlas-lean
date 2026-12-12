# Frobenius on polynomial coefficients and exponents

Let $R$ be a commutative semiring with identity and exponential characteristic $q$. For each $f\in R[X]$, first substitute $X^q$ for $X$, then apply $r\mapsto r^q$ to the coefficients of the resulting polynomial. This gives $f^q$. In coefficients, if $f=\sum_i a_iX^i$, the identity is

$$f(X)^q=\sum_i a_i^q X^{iq}.$$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Theorem 5.10, proof, p. 66, for the displayed calculation over the prime field, where Frobenius fixes each coefficient. The coefficient-wise operation over general commutative semirings is the pinned identity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.map_frobenius_expand](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Expand.lean#L262 "Polynomial.map_frobenius_expand").
