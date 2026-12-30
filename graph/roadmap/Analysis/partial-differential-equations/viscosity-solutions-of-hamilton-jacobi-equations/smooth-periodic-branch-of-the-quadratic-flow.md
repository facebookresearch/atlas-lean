# The smooth periodic branch of quadratic Hamilton–Jacobi flow

Let $g:\mathbb R^d\to\mathbb R$ be smooth and $\mathbb Z^d$-periodic with $d\ge1$. Suppose $D^2g\ge mI$ for a real $m$. For $t\ge0$ with $1+tm>0$, let $Y=Y(x,t)$ be the unique solution of $x=Y+t\nabla g(Y)$. Then

$$
u(x,t)=g(Y)+\frac t2|\nabla g(Y)|^2
$$

is smooth, including up to $t=0$, is periodic in $x$, and satisfies

$$
u(x,0)=g(x),\quad \nabla_xu=\nabla g(Y),\quad
u_t=-\tfrac12|\nabla g(Y)|^2,\quad
D_x^2u=A(I+tA)^{-1},\qquad A=D^2g(Y).
$$

For positive times in this range $u$ equals the minimum of $g(y)+|x-y|^2/(2t)$ over $y\in\mathbb R^d$.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Inverting the quadratic characteristic map by minimization](inverting-the-quadratic-characteristic-map.md)
- [Implicit function theorem](../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- The chain rule and symmetry of the Hessian of a smooth function.

## Expansion

Check the time and sign conventions. Differentiate the implicit equation jointly in space and time, without dividing by time at the initial slice.

## Sources

- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, for the Hamilton–Jacobi equation. The argument for this formulation is in the contributing change.
