# Coprimality test for polynomial separability

Let $f\ne 0$ be a [polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) over a field $F$, and let $L$ be a [splitting field](../splitting-field-existence.md) of $f$ over $F$. Each root of $f$ in $L$ has multiplicity one if and only if the monic greatest common divisor of $f$ and its formal derivative $f'$ in $F[X]$ is $1$.

## Remarks

[Mathlib’s splitting criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L460 "Polynomial.nodup_aroots_iff_of_splits") allows any extension field in which $f$ splits. Its [polynomial separability condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L47 "Polynomial.separable_def'") is the existence of a Bézout identity $af+bf'=1$; this formulation also makes sense over a commutative semiring.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 2, Proposition 2.21 and Definition 2.22, pp. 32–33, for field coefficients.
- K. Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), PDF of 21 March 2025, Definition 1.1 and Theorem 2.1, pp. 1–2, for the test over a field.
- Pinned Mathlib: [Polynomial.nodup_aroots_iff_of_splits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L460 "Polynomial.nodup_aroots_iff_of_splits").
