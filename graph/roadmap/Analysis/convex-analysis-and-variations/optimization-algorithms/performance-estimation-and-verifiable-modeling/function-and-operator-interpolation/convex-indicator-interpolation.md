# Interpolation by a closed convex set indicator

Let $E$ be a finite-dimensional real inner-product space with induced norm $\|\cdot\|$, and let $I$ be a finite nonempty index set. For each $i\in I$, take $x_i,g_i\in E$ and $f_i\in\mathbb R$. Fix $D\in[0,+\infty]$. There is a nonempty closed convex set $Q\subseteq E$ satisfying $\|q\|\le D$ for every $q\in Q$, whose indicator $\iota_Q$ takes the value $0$ on $Q$ and $+\infty$ elsewhere and satisfies $\iota_Q(x_i)=f_i$ and $g_i\in\partial\iota_Q(x_i)$ for all $i\in I$, if and only if

$$
f_i=0,\qquad \|x_i\|\le D,\qquad \langle g_j,x_i-x_j\rangle\le 0\quad\text{for every }i,j\in I.
$$

Here the subgradient condition means $\iota_Q(y)\ge f_i+\langle g_i,y-x_i\rangle$ for every $y\in E$. For $D=+\infty$, the norm bound imposes no restriction.

## Depends on

- [Exact interpolability by a function class](function-class-interpolability.md)

## Proof depends on

None.

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," SIAM Journal on Optimization 27(3):1283–1313 (2017), doi:10.1137/16M108104X, Section 3.3, Theorem 3.6, radius case.
