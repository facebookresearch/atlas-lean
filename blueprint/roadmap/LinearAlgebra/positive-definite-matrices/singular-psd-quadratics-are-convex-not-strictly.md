# Singular PSD quadratics are convex, not strictly

This page concerns the quadratic form of a real symmetric matrix that is positive semidefinite but not invertible. It asks whether such a form is convex and whether it is strictly convex.

Let $A$ be a real symmetric $n \times n$ matrix and $q(x) = x^{\mathsf T}Ax$ for $x \in \mathbb{R}^n$, where $x^{\mathsf T}$ is the transpose of $x$. The matrix $A$ is positive semidefinite when $x^{\mathsf T}Ax \ge 0$ for every $x \in \mathbb{R}^n$, and singular when it is not invertible. Its kernel is $\ker A = \{v \in \mathbb{R}^n : Av = 0\}$. A function $f$ on $\mathbb{R}^n$ is convex when $f(tx + (1-t)y) \le tf(x) + (1-t)f(y)$ for all $x, y \in \mathbb{R}^n$ and $0 < t < 1$. It is strictly convex when the inequality is strict for all $x \ne y$.

**Theorem.** Let $A$ be a real symmetric $n \times n$ matrix and $q(x) = x^{\mathsf T}Ax$. If $A$ is positive semidefinite and singular, $q$ is convex but not strictly convex, being constant along $\ker A$.

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.1.4, Examples (quadratic functions), <https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf>. The source states a special case or part of the statement; the rest is derived on this page.
