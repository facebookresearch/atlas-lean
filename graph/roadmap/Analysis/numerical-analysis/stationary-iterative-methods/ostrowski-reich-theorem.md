# Ostrowski–Reich theorem

Let $A$ be a nonempty real symmetric square matrix with positive diagonal entries. Say an iteration **converges** if, for every right-hand side $b$ and every starting vector $x_0$, its iterates tend to a vector $x$ satisfying $Ax=b$.

For each $0<\omega<2$, the [successive overrelaxation iteration](sor-iteration.md) with parameter $\omega$ converges if and only if $A$ is positive definite. If $A$ is positive definite, Gauss–Seidel ($\omega=1$) converges, and SOR converges exactly for the real parameters $0<\omega<2$. At $\omega=0$, the update keeps the old vector.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*, 2nd ed.](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), SIAM (2003), §4.2.4, Theorem 4.10 and the preceding paragraph, p. 122, for the fixed-weight equivalence. The zero-weight convention is the specialization of §4.1 (4.12), p. 107.
- J. W. Demmel, Math 221, Fall 2024, [Lecture 12: Splitting Methods](https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt), Theorem 3, for the exact parameter interval in the positive definite case. The notes refer to Theorem 6.5 of Demmel's textbook (not read).
