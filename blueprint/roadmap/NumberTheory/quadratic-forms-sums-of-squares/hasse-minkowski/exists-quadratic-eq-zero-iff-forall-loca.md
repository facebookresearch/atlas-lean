# Hasse–Minkowski theorem for zeros of rational quadratic forms

Let
$f(x) = \sum_{i,j=1}^n a_{ij} x_i x_j$ with $a_{ij} \in \mathbb{Q}$. Then $f$ has a zero
$x \neq 0$ in $\mathbb{Q}^n$ if and only if it has a zero $x \neq 0$ in $\mathbb{R}^n$ and a zero
$x \neq 0$ in $\mathbb{Q}_p^n$ for every prime $p$.

The matrix $(a_{ij})$ need not be symmetric (the source takes $a_{ij} = a_{ji}$; the form is the
same as that of the symmetrized matrix), and $n$ may be $0$ (then no side holds).

The proof diagonalizes the form over $\mathbb{Q}$ (`QuadraticForm.equivalent_weightedSumSquares`),
carries the change of variables to $\mathbb{R}$ and each $\mathbb{Q}_p$, and applies
`Rat.exists_diagonal_eq_zero_iff_forall_local`.

## Sources

- A. V. Sutherland, *18.782 Introduction to Arithmetic Geometry*, MIT, Fall 2013, Lecture 11, Theorem 11.12 and its proof, pp. 4–5, which first reduces to diagonal forms, <https://math.mit.edu/classes/18.782/2013fa/LectureNotes11.pdf>.
