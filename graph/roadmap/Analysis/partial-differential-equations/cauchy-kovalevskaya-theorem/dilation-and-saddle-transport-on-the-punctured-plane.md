# Dilation and saddle transport on the punctured plane

Consider real $C^1$ solutions on $\mathbb R^2\setminus\{(0,0)\}$. Changing the sign of one coefficient gives two different criteria for continuity at the missing point.

- For $xu_x+yu_y=0$, all solutions are $u(r\cos\theta,r\sin\theta)=g(\theta)$, $r>0$, for $2\pi$-periodic $g\in C^1(\mathbb R)$. A continuous extension to the origin exists exactly when $g$ is constant.
- For $xu_x-yu_y=0$, choose $F_+,F_-\in C^1(\mathbb R)$ with $F_+(0)=F_-(0)=a$ and $F_+^\prime(0)=F_-^\prime(0)$. Set $u(x,y)=F_+(xy)$ when $x>0$, $u(x,y)=F_-(xy)$ when $x<0$, and $u(0,y)=a$ for $y\ne0$. These are exactly the solutions. Every such solution has the continuous extension $u(0,0)=a$.

The two saddle profiles need not be identical away from zero.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion links:

- A page stating that a $C^1$ function is constant along each integral curve of a vector field $V$ when $V\cdot\nabla u=0$, applied to the dilation field $(x,y)$ and the saddle field $(x,-y)$ (no page yet).
- A page on polar coordinate charts $(r,\theta)\mapsto(r\cos\theta,r\sin\theta)$ on $(0,\infty)\times(\alpha,\alpha+2\pi)$ as smooth diffeomorphisms onto the plane minus a closed ray (no page yet).
- [Inverse function theorem](../../calculus-in-normed-spaces/inverse-function-theorem.md), for the smoothness of the inverse polar charts.
- A page stating that a function with continuous partial derivatives on an open subset of $\mathbb R^2$ is $C^1$ there (no page yet).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=49), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.1, Problem 2(a), printed p. 39, for the two equations on the punctured plane treated here. The main result is derived here.
