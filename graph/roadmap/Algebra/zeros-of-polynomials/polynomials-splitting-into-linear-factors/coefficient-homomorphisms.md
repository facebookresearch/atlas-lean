# Splitting is preserved by mapping coefficients

Let $R$ and $S$ be unital semirings and let $\varphi:R\to S$ be a unital semiring homomorphism. If $f\in R[X]$ splits over $R$, then the polynomial obtained by applying $\varphi$ to every coefficient of $f$ splits over $S$.

The claim does not require $\varphi$ to be injective or to preserve the degree of this particular polynomial.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), p. 31, paragraph after equation (4), for transport of a linear factorization along a field isomorphism. The forward implication at the pin also covers arbitrary semiring maps.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Splits.map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L84 "Polynomial.Splits.map").
