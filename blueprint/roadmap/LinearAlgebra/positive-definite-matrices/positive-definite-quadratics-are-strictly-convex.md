# Positive-definite quadratics are strictly convex

This page concerns the quadratic form of a real symmetric matrix. It asks what positive definiteness of the matrix implies for the convexity of that form, and it measures the gap in the convexity inequality.

Let $A$ be a real symmetric $n \times n$ matrix and $q(x) = x^{\mathsf T}Ax$ for $x \in \mathbb{R}^n$, where $x^{\mathsf T}$ is the transpose of $x$. The matrix $A$ is positive definite when $x^{\mathsf T}Ax > 0$ for every $x \ne 0$. A function $f$ on $\mathbb{R}^n$ is strictly convex when $f(tx + (1-t)y) < tf(x) + (1-t)f(y)$ for all $x \ne y$ in $\mathbb{R}^n$ and $0 < t < 1$.

**Theorem.** Let $A$ be a real symmetric $n \times n$ matrix and $q(x) = x^{\mathsf T}Ax$. If $A$ is positive definite, $q$ is strictly convex: for $x \ne y$ and $0 < t < 1$, $tq(x) + (1-t)q(y) - q(tx + (1-t)y) = t(1-t)q(x - y) > 0$.

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.1.4, Examples (quadratic functions), <https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf>. The source states a special case or part of the statement; the rest is derived on this page.
