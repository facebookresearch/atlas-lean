# Minimizers of singular PSD quadratic objectives

This page concerns minimizing a quadratic objective with a linear term when the matrix is positive semidefinite and singular. It asks when minimizers exist, what set they form, and how the objective behaves when no minimizer exists.

Let $A$ be a real symmetric $n \times n$ matrix and $q(x) = x^{\mathsf T}Ax$ for $x \in \mathbb{R}^n$, where $x^{\mathsf T}$ is the transpose of $x$. The matrix $A$ is positive semidefinite when $x^{\mathsf T}Ax \ge 0$ for every $x \in \mathbb{R}^n$, and singular when it is not invertible. The kernel of $A$ is $\ker A = \{v \in \mathbb{R}^n : Av = 0\}$, and the range of $A$ is $\{Ax : x \in \mathbb{R}^n\}$. For $b \in \mathbb{R}^n$, a minimizer of the objective $q(x) - 2b^{\mathsf T}x$ is a point $x \in \mathbb{R}^n$ at which the objective attains its least value. In the expression $tv$, $t$ is a real parameter.

**Theorem.** Let $A$ be a real symmetric $n \times n$ matrix that is positive semidefinite and singular, and let $q(x) = x^{\mathsf T}Ax$. Then for $b \in \mathbb{R}^n$ the objective $q(x) - 2b^{\mathsf T}x$ has minimizers exactly when $b$ lies in the range of $A$, and they form the affine set $\{x : Ax = b\}$, with more than one point; if $b$ is not in the range, there is $v \in \ker A$ with $b^{\mathsf T}v > 0$ and the objective is unbounded below along $tv$.

## Sources

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.1.4, Examples (quadratic functions), <https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf>. The source states a special case or part of the statement; the rest is derived on this page.
