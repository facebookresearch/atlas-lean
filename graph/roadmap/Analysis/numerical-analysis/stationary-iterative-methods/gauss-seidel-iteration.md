# Gauss–Seidel iteration

Let $K$ be a field, $\iota$ a finite linearly ordered index set, and $A$ a
square matrix over $K$ indexed by $\iota$. Write $A=D-E-F$, where $D$ is the
diagonal of $A$, and $-E$ and $-F$ are its strict lower and upper parts.
In particular, $-E$ has entries $a_{ij}$ for $j<i$ and zero elsewhere.
For $b,x\in K^\iota$, the Gauss–Seidel step for $Ax=b$ is the affine step
with $M=D-E$ and $N=M-A$:

$$
x\longmapsto M^{-1}(M-A)x+M^{-1}b.
$$

There is no nonsingularity hypothesis on $A$ or $M$. Here the matrix inverse
is Mathlib’s total inverse: $M^{-1}$ is the zero matrix if $M$ is singular,
so in that case the step returns zero for every $b$ and $x$. The strict
lower part, and thus the choice of step, depends on the index order.

## Related topics

- [Splitting iteration](splitting-iteration.md) in the nonsingular case
- [The Gauss–Seidel preconditioner is nonsingular for nonzero diagonal entries](is-unit-det-gauss-seidel-preconditioner.md)
- [Iteration matrix of a splitting](splitting-iteration-matrix-eq.md)
- [Jacobi iteration](jacobi-and-gauss-seidel-iteration-matrices.md)
- [Successive overrelaxation](sor-iteration.md)

## Sources

- [Y. Saad, *Iterative Methods for Sparse Linear Systems* (2nd ed., §4.1, (4.6)–(4.8), p. 107; §4.1.2, (4.21)–(4.23), (4.25), p. 113)](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf). SIAM, 2003. The cited iteration has nonzero diagonal entries.
