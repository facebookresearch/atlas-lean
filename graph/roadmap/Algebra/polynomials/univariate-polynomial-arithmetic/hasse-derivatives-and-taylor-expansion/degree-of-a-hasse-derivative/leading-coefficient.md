# The top Hasse derivative recovers the leading coefficient

Let $f\in R[X]$ for a unital semiring $R$, and let $d$ be its natural degree. Write $a$ for the leading coefficient of $f$. The Hasse derivative of order $d$ is the constant polynomial with value $a$:

$$D_d f=C(a).$$

Here $C:R\to R[X]$ sends a coefficient to its constant polynomial. For $f=0$, both $d$ and $a$ are zero.

## Related results

- [The Hasse derivative of a monomial](../monomials.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.hasseDeriv_natDegree_eq_C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L194 "Polynomial.hasseDeriv_natDegree_eq_C").
