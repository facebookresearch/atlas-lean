# Successive overrelaxation

Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let the index set $\{1, \dots, n\}$ be finite and linearly ordered, and let $A$ be an $n \times n$ matrix over $\mathbb{K}$ with every diagonal entry $a_{ii} \ne 0$. For a real $\omega \ne 0$, the *successive overrelaxation* (SOR) [splitting](splitting-iteration.md) $A = M - N$ has left matrix

$$M_{ij} = \begin{cases} a_{ij} & j < i, \\ a_{ii}/\omega & j = i, \\ 0 & j > i, \end{cases}$$

the [lower part of $A$ with the diagonal replaced](../classical-stationary-splittings/lower-with-diagonal.md) by $a_{ii}/\omega$, which is nonsingular, and right matrix $N = M - A$.

## Remarks

[Sor one](../classical-stationary-splittings/sor-one.md) states that for $\omega = 1$ the SOR splitting is the [Gauss–Seidel splitting](../classical-stationary-splittings/gauss-seidel.md).

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, 2003, Section 4.1, the SOR iteration (4.12) and the componentwise form after it, the preconditioner (4.26), and the formula for $M_{SOR}$ before Theorem 4.16. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- J. W. Demmel, Math 221 (Applied Numerical Linear Algebra), University of California, Berkeley, Fall 2024, typed notes of Lecture 12 (Splitting Methods, 12 November 2024), the description of SOR as a loop and as a splitting. <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>
