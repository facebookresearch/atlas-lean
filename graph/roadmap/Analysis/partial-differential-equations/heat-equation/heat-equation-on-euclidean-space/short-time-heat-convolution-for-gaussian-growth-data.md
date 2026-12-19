# Short-time heat convolution for data of Gaussian growth

Let $f:\mathbb R^n\to\mathbb R$ be measurable, and suppose $|f(y)|\le M\exp(c|y|^2/2)$ for all $y$, where $M$ is finite and $c>0$. Write $p_t(z)=(2\pi t)^{-n/2}\exp(-|z|^2/(2t))$ for $t>0$. On $(0,1/c)\times\mathbb R^n$, the spatial convolution $u(t,x)=\int_{\mathbb R^n}p_t(x-y)f(y)\,dy$ is smooth. For every nonnegative integer $j$ and every spatial multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)$ of nonnegative integers,

$$
\partial_x^\alpha\partial_t^j u(t,x)
=\int_{\mathbb R^n}(\partial_x^\alpha\partial_t^j p_t)(x-y)f(y)\,dy.
$$

Here $\partial_x^\alpha$ takes $\alpha_i$ derivatives in coordinate $i$. In particular $\partial_t u=\tfrac12\Delta_x u$ throughout this time interval.

## Depends on

- [Gaussian bounds on spatial growth](gaussian-bounds-on-spatial-growth.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Heat convolution](../heat-convolution.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Multi-indices of order at most $k$](../../../function-spaces/sobolev-classes-on-space-time-cylinders/multi-indices.md)
- [Partial derivative](../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [The heat kernel is integrable](../integrable-heat-kernel.md)
- [The heat kernel solves the heat equation](../heat-kernel-has-deriv-at-time-eq-laplaci.md)

## Expansion

- Prove that $\partial_x^\alpha\partial_t^jp_t(x)=q(t^{-1},x)\,p_t(x)$ for a polynomial $q$ depending on $\alpha$ and $j$ (stated without proof in Driver, 2003, §45.1, proof of Proposition 45.4, p. 952).
- Prove that for $x_0\in\mathbb R^n$ and small $\epsilon>0$ the function $y\mapsto\sup\{|(\partial_x^\alpha\partial_t^jp_t)(x-y)f(y)|:\epsilon\le t\le c^{-1}-\epsilon,\ |x-x_0|<\epsilon\}$ is integrable on $\mathbb R^n$ (stated without proof in Driver, 2003, §45.1, proof of Proposition 45.4, p. 952).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 45, (45.3), p. 949; §45.1, Proposition 45.4 and (45.5), p. 952.

## Related topics

- [The heat convolution is smooth at positive time](../heat-convolution-smooth.md)
- [The heat convolution solves the heat equation](../heat-convolution-satisfies-heat-equation.md)
