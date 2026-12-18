# Sylvester matrix of two polynomials

Let $R$ be a semiring with identity, not necessarily commutative. For $f,g\in R[X]$ and integers $m,n\geq 0$, the Sylvester matrix $S_{m,n}(f,g)$ has $m+n$ rows and columns, numbered from zero. Its columns are given by two blocks:

- For $0\leq j<m$, place the coefficients $g_0,\ldots,g_n$ in column $j$, starting at row $j$.
- For $0\leq j<n$, place $f_0,\ldots,f_m$ in column $m+j$, starting at row $j$.

Here $f_i$ and $g_i$ are coefficients of $X^i$. All other entries are zero. The sizes are independent of the degrees: coefficients beyond the indicated lists are not used. If $m=n=0$ the matrix is empty.

## Sources

- J. S. Milne, [*Algebraic Geometry*](https://www.jmilne.org/math/CourseNotes/AG.pdf), v6.10 (11 November 2024), Chapter 7, §d, p. 166, display preceding Proposition 7.27, for the field-coefficient matrix in descending-coefficient row convention. The semiring definition and the column ordering here follow the pinned declaration.
- Pinned Mathlib: [Polynomial.sylvester](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L51 "Polynomial.sylvester").
