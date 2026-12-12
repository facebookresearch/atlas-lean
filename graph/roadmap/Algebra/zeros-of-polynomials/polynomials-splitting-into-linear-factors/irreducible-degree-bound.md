# An irreducible split polynomial has degree at most one

Let $R$ be a commutative unital semiring. Suppose $f\in R[X]$ splits and is irreducible as an element of the polynomial semiring: it is not a unit, and in each factorization into two factors one of them is a unit. Then the natural degree of $f$ is at most one, with the natural degree of the zero polynomial set to zero.

The bound does not exclude constant irreducible elements when the coefficients do not form a field.

## Sources

- Yan Tao, [*Polynomials II – Divisibility and Irreducibles*](https://circles.math.ucla.edu/circles/lib/data/Handout-3388-2949.pdf), UCLA Math Circle, 13 February 2022, §2, Problem 4, p. 2, for reducibility of a split polynomial of degree at least two over the reals or complexes. The general degree bound is for commutative semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Splits.natDegree_le_one_of_irreducible](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L175 "Polynomial.Splits.natDegree_le_one_of_irreducible").
