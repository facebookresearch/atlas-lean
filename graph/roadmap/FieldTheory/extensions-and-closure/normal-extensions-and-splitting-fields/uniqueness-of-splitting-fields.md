# Splitting fields are unique up to base-field isomorphism

Let $f\in F[X]$ be nonconstant over a field $F$, and denote the chosen splitting field of $f$ by $S_f$. For every splitting field $E$ of $f$ over $F$, there exists a field isomorphism $E\to S_f$ whose restriction to $F$ is the identity.

## Remarks

The pinned construction compares any splitting field to a chosen splitting field of the polynomial. Its polynomial argument need not be nonconstant.

## Sources

- K. Conrad, [*Splitting Fields*](https://kconrad.math.uconn.edu/blurbs/galoistheory/splittingfields.pdf), PDF of 16 April 2017, Theorem 1.4, existence of a base-field isomorphism and the clarification following it, p. 2.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Chapter 2, Corollary 2.13 and Warning 2.16, p. 30.
- Pinned Mathlib: [Polynomial.IsSplittingField.algEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/SplittingField/Construction.lean#L304 "Polynomial.IsSplittingField.algEquiv").
