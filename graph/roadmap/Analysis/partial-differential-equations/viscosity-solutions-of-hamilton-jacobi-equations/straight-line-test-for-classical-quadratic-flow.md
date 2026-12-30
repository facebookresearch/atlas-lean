# A straight-line test for classical quadratic Hamilton–Jacobi solutions

Let $d\ge1$, $b>0$, and suppose $u:\mathbb R^d\times[0,b)\to\mathbb R$ is continuous and $C^2$ at positive times, with $u_t+|\nabla_xu|^2/2=0$ there. Put $g=u(\cdot,0)$. For $0<t<b$, $x\in\mathbb R^d$ and $p=\nabla_xu(x,t)$,

$$
u(x,t)=g(x-tp)+\frac t2|p|^2
=\min_{y\in\mathbb R^d}\left(g(y)+\frac{|x-y|^2}{2t}\right).
$$

Neither periodicity nor a bound on the gradient near time zero is assumed.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): uniqueness for a linear equation on a compact positive-time segment, reversing time if necessary.
- The chain rule, equality of mixed second derivatives and the fundamental theorem of calculus.

## Expansion

Check the Hamiltonian convention. Compare the solution with every affine path to the endpoint. Use the endpoint gradient as velocity on the path giving equality, then pass to time zero by continuity.

## Sources

- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, for the Hamilton–Jacobi equation. The argument for this formulation is in the contributing change.
