# Convergence of stationary iterations

Let $G$ be an $n \times n$ complex matrix. If its spectral radius satisfies $\rho(G) < 1$, then $I - G$ is nonsingular and, for every vector $f$ and every starting vector $x_0$, the iteration $x_{k+1} = G x_k + f$ converges to the unique solution $x^*$ of $x = Gx + f$, with error $x_k - x^* = G^k (x_0 - x^*)$. Conversely, if the iteration converges for every $f$ and every $x_0$, then $\rho(G) < 1$.

In particular a [splitting iteration](splitting-iteration.md) for $Ax = b$ converges from every starting vector, for every $b$, exactly when its iteration matrix $M^{-1}N$ has spectral radius less than $1$. For every submultiplicative complex matrix norm $p$, including every induced operator norm, $\rho(G) \le p(G)$. In particular, if $p(G) < 1$ for some such norm, then $\rho(G) < 1$.

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §4.2.1, equation (4.30), Theorem 4.1 and Corollary 4.2. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- J. W. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024, Lecture 12, *Splitting Methods*, 12 November 2024, splitting criterion and operator-norm lemmas. <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>
- Chi-Kwong Li, *Math 408: Advanced Linear Algebra*, Chapter 5, “Norms on matrices”, spectral-radius theorem (a), for all submultiplicative matrix norms. <https://www.math.wm.edu/~ckli/Courses/408/408note-5.pdf>
