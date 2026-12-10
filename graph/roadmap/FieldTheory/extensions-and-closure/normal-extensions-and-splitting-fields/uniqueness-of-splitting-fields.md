# Splitting fields are unique up to base-field isomorphism

Fix a nonconstant polynomial $f\in F[X]$ over a field $F$. If $E$ and $L$ are splitting fields of $f$ over $F$, there is an isomorphism of fields $E\to L$ that is the identity on $F$. It is the isomorphism class that is unique, not the choice of isomorphism.

## Remarks

The pinned construction compares any splitting field to a chosen splitting field of the polynomial. Its polynomial argument need not be nonconstant.

## Sources

- K. Conrad, [*Splitting Fields*](https://kconrad.math.uconn.edu/blurbs/galoistheory/splittingfields.pdf), PDF of 16 April 2017, Theorem 1.4, existence of a base-field isomorphism and the clarification following it, p. 2.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Chapter 2, Corollary 2.13 and Warning 2.16, p. 30.
- Pinned Mathlib: [Polynomial.IsSplittingField.algEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/SplittingField/Construction.lean#L304 "Polynomial.IsSplittingField.algEquiv").
