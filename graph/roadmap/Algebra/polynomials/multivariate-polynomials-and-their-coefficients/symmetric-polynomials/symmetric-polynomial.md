# Symmetry under permutation of variables

Let $R$ be a commutative semiring with identity, $S$ a set, and $f$ a formal polynomial
over $R$ in variables $(X_i)_{i\in S}$. The polynomial $f$ is **symmetric** if, for every
bijection $\sigma:S\to S$, substituting $X_{\sigma(i)}$ for each $X_i$ leaves $f$ equal
to the original polynomial. Equality here is in the polynomial semiring, not just equality
of the functions obtained by evaluation.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Chapter 5, “Symmetric polynomials,” opening definition, p. 78 (finite variable set over a ring).
- Pinned formal statement: [MvPolynomial.IsSymmetric](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.lean#L110 "MvPolynomial.IsSymmetric").
