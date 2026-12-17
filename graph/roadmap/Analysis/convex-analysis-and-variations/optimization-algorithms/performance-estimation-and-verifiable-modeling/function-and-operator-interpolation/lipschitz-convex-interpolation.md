# Nonsmooth Lipschitz convex interpolation

Let $E$ be a finite-dimensional real inner-product space with induced norm $\|\cdot\|$, let $M\ge 0$ be real, and let $I$ be a finite nonempty index set. For each $i\in I$, take $x_i,g_i\in E$ and $f_i\in\mathbb R$. There is a convex function $f:E\to\mathbb R$ with $|f(x)-f(y)|\le M\|x-y\|$ for all $x,y\in E$, such that $f(x_i)=f_i$ and $g_i\in\partial f(x_i)$ for every $i\in I$, if and only if

$$
f_i\ge f_j+\langle g_j,x_i-x_j\rangle\quad\text{for all }i,j\in I,\qquad \|g_i\|\le M\quad\text{for all }i\in I.
$$

The subgradient condition means $f(y)\ge f_i+\langle g_i,y-x_i\rangle$ for every $y\in E$.

## Depends on

- [Exact interpolability by a function class](function-class-interpolability.md)

## Proof depends on

- [Strongly convex interpolation on a radius-bounded domain](convex-interpolation-bounded-radius.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," SIAM Journal on Optimization 27(3):1283–1313 (2017), doi:10.1137/16M108104X, Theorem 3.2 and Section 3.2, Theorem 3.5 with $L=\infty$.
