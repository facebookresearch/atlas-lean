# Strongly convex interpolation on a radius-bounded domain

Let $E$ be a finite-dimensional real inner-product space with induced norm $\|\cdot\|$. Let $I$ be a finite nonempty index set, with $x_i,g_i\in E$ and $f_i\in\mathbb R$ for each $i\in I$. The sample points need not be distinct. Fix real numbers $D,\mu\ge 0$.

There exists a proper lower semicontinuous function $f:E\to\mathbb R\cup\{+\infty\}$ such that $x\mapsto f(x)-\tfrac{\mu}{2}\|x\|^2$ is convex, its effective domain $A=\{x\in E:f(x)<+\infty\}$ satisfies $\|x\|\le D$ for every $x\in A$, and $f(x_i)=f_i$ and $g_i\in\partial f(x_i)$ for every $i\in I$, if and only if

$$
f_i\ge f_j+\langle g_j,x_i-x_j\rangle+\frac{\mu}{2}\|x_i-x_j\|^2\quad\text{for all }i,j\in I,\qquad \|x_i\|\le D\quad\text{for all }i\in I.
$$

Here proper means finite somewhere, and $g_i\in\partial f(x_i)$ means $f(y)\ge f_i+\langle g_i,y-x_i\rangle$ for every $y\in E$.

## Depends on

- [Exact interpolability by a function class](function-class-interpolability.md)
- [The class of smooth strongly convex functions](smooth-strongly-convex-function-class.md)

## Proof depends on

None.

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," SIAM Journal on Optimization 27(3):1283–1313 (2017), doi:10.1137/16M108104X, Section 3.2, Theorem 3.4, radius case.
