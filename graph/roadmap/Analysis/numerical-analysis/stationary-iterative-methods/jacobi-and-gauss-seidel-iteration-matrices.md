# Jacobi iteration

Let $K$ be a field, $\iota$ a finite index set with decidable equality, and
$A$ a square matrix over $K$ indexed by $\iota$. Let $D$ be the diagonal of
$A$. For $b,x\in K^\iota$, the Jacobi step for $Ax=b$ is the affine step
with $M=D$ and $N=D-A$:

$$
x\longmapsto D^{-1}(D-A)x+D^{-1}b.
$$

There is no nonsingularity hypothesis on $A$ or $D$. Here the matrix inverse
is Mathlib’s total inverse: $D^{-1}$ is the zero matrix if $D$ is singular,
so in that case the step returns zero for every $b$ and $x$. No order on the
indices is used.

## Related topics

- [Splitting iteration](splitting-iteration.md) in the nonsingular case
- [The Jacobi preconditioner is nonsingular for nonzero diagonal entries](is-unit-det-jacobi-preconditioner.md)
- [Iteration matrix of a splitting](splitting-iteration-matrix-eq.md)
- [Gauss–Seidel iteration](gauss-seidel-iteration.md)

## Sources

- [Y. Saad, *Iterative Methods for Sparse Linear Systems* (2nd ed., §4.1, (4.4)–(4.5), pp. 106–107; §4.1.2, (4.21)–(4.24), p. 113)](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf). SIAM, 2003. The cited iteration has nonzero diagonal entries.
