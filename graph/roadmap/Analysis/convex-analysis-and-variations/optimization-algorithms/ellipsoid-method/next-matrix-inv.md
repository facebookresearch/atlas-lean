# Inverse of the matrix after a central-cut step

For a positive definite $A$, the inverse of the [matrix after the step](next-matrix.md), taken as Lean's totalised matrix inverse (the zero matrix for a singular matrix), satisfies

$$
A'^{-1} = \frac{n^2 - 1}{n^2} \Bigl( A^{-1} + \frac{2}{n - 1} \, \frac{c c^\top}{c^\top A c} \Bigr).
$$

For $n \ge 2$ and $c \ne 0$ this is the Sherman–Morrison formula for the rank-one update $A - \beta\, b b^\top$ with $\beta = 2/(n+1)$ and $b = A c / \sqrt{c^\top A c}$: since $A^{-1} b = c/\sqrt{c^\top A c}$ and $b^\top A^{-1} b = 1$, the correction is $\frac{\beta}{1 - \beta} A^{-1} b b^\top A^{-1} = \frac{2}{n-1} \frac{c c^\top}{c^\top A c}$. In this nondegenerate case the proof checks $A' \cdot A'^{-1} = I$ on the basis vectors. For $c = 0$ the cut direction is $0$, so $A' = \frac{n^2}{n^2-1} A$ and both sides equal $\frac{n^2-1}{n^2} A^{-1}$. For $n \le 1$ the identity holds only through Lean's convention $x / 0 = 0$: at $n = 1$ the new matrix is $0$ (even for positive definite $A$), so it has no multiplicative inverse and both sides are $0$, and at $n = 0$ there is only one matrix.

## Sources

- M. X. Goemans, *Lecture notes on the ellipsoid algorithm*, MIT 18.433 Combinatorial Optimization, Handout 19 (4 May 2009), <https://math.mit.edu/~goemans/18433S09/ellipsoid.pdf>, equation (5) (the matrix $A'$; the inverse is not written there).
