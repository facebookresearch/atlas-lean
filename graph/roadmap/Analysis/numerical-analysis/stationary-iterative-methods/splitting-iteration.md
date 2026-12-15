# Splitting iteration

Let $K$ be a field, $\iota$ a finite set and $A$ a square matrix over $K$ with rows and columns indexed by $\iota$. A *splitting* of $A$ is a pair of matrices $M$ and $N$ over $K$, indexed by $\iota$, with $M$ nonsingular and $M - N = A$. For a vector $b \in K^\iota$, one stationary splitting iteration for $Ax = b$ is the map $K^\iota \to K^\iota$,

$$x \mapsto M^{-1} N x + M^{-1} b.$$

## Remarks

**The source's claims beyond the statement above.** Saad writes: "given the matrix splitting $A = M - N$, … a linear fixed-point iteration can be defined by the recurrence $x_{k+1} = M^{-1} N x_k + M^{-1} b$" (Section 4.1.2, equations (4.21)–(4.22), p. 113).

## Related topics

- [Iteration matrix of a splitting](splitting-iteration-matrix-eq.md)
- [Fixed points solve the original system](splitting-step-eq-self-iff.md)
- [Preconditioned fixed-point equation](splitting-step-eq-self-iff-preconditione.md)
- [Limit of a splitting iteration](mul-vec-eq-of-tendsto-splitting-step.md)
- [Jacobi iteration](jacobi-and-gauss-seidel-iteration-matrices.md)
- [Gauss–Seidel iteration](gauss-seidel-iteration.md)
- [Successive overrelaxation](sor-iteration.md)

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, 2003, Section 4.1.2, equations (4.21)–(4.22), p. 113. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- J. W. Demmel, Math 221 (Applied Numerical Linear Algebra), University of California, Berkeley, Fall 2024, typed notes of Lecture 12 (Splitting Methods, 12 November 2024), the definition of a splitting ("A splitting of A is a decomposition A = M - K with M nonsingular"). <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>
