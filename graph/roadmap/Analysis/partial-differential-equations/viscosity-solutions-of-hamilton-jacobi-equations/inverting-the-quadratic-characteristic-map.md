# Inverting the quadratic characteristic map by minimization

Let $g:\mathbb R^d\to\mathbb R$ be $C^2$ and bounded below, with $d\ge1$. Suppose $D^2g(y)\ge m I$ as quadratic forms at every $y$, for some real $m$. For $t>0$ set $F_t(y)=y+t\nabla g(y)$. For every $x$ the minimum

$$
\min_y\left(g(y)+\frac{|x-y|^2}{2t}\right)
$$

is attained. If $1+tm>0$, $F_t$ is bijective and the unique minimizer is $F_t^{-1}(x)$. Its inverse is Lipschitz with constant $1/(1+tm)$.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- A continuous coercive function on Euclidean space attains its minimum, and a differentiable function has zero gradient at a minimum.
- The fundamental theorem of calculus along a segment and the Cauchy–Schwarz inequality.

## Expansion

Check the sign of the quadratic cost. Integrate the derivative of the characteristic map between two possible preimages and keep the lower bound on its quadratic form.

## Sources

- Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, for the Hamilton–Jacobi equation. The argument for this formulation is in the contributing change.
