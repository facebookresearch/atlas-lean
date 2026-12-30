# Interior Cauchy estimates for heat solutions

Let $n\ge 1$, let $U\subseteq\mathbb R^n$ be open and let $T>0$. Suppose $u:U\times(0,T]\to\mathbb R$ is continuous with continuous spatial derivatives through order two and a continuous first time derivative, and satisfies $\partial_t u=\Delta_xu$, where $\Delta_x=\sum_{i=1}^n\partial_{x_i}^2$. Derivatives at the top time are understood from below.

For $x_0\in U$, $0<t_0\le T$ and $r>0$, write

$$
Q_r=\{(x,t):\lVert x-x_0\rVert\le r,\ t_0-r^2\le t\le t_0\}.
$$

For each pair of nonnegative integers $k,\ell$ there is a constant $C_{n,k,\ell}>0$ such that, whenever $Q_r\subseteq U\times(0,T]$,

$$
\max_{Q_{r/2}} |D_x^k\partial_t^\ell u|
\le \frac{C_{n,k,\ell}}{r^{n+2+k+2\ell}}\int_{Q_r}|u(x,t)|\,dx\,dt.
$$

Here $D_x^k$ denotes any spatial partial derivative of total order $k$, an order of zero means no differentiation in that variable, and the integral uses space-time Lebesgue measure.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): the two-sided time derivative for $0<t<T$ only.
- [A derivative vector within a set](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/derivative-vector-within-a-set.md): at $T$ take the derivative of $t\mapsto u(x,t)$ within $(0,T]$ for fixed $x$. For higher orders take each successive time derivative within the same interval.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative](../../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Mixed partial derivative](../../../../function-spaces/sobolev-embedding-theorem/mixed-deriv.md): for $D_x^k$ take a spatial multi-index of total order $k$ at fixed time.
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Interior smoothness of a classical heat solution on a cylinder](interior-smoothness-of-classical-heat-solutions-on-a-cylinder.md), below the top time; at the top time the next two pages give the derivatives from below
- [Localized heat-kernel representation of a classical solution](localized-heat-kernel-representation.md), on the unit cylinder after rescaling
- [Uniform bounds for the differentiated localized heat kernel](uniform-bounds-for-the-differentiated-localized-heat-kernel.md), on the half cylinder, including the top time
- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Changing variables for a nonnegative integrand](../../../../real-functions/multivariable-calculus/integration-in-several-variables/the-jacobian-change-of-variables-formula/changing-variables-for-a-nonnegative-integrand.md): the space-time change of variables in the parabolic rescaling.

## Expansion

The localized integral formula and the uniform bounds on its differentiated kernel, including the top time, have pages, listed above; parabolic rescaling recovers the radius dependence.

- Check the hypotheses and the radius dependence of the estimate against the cited notes, including the convention for derivatives at the top time.

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), *Parabolic Partial Differential Equations*, version of 23 June 2017, §1.1, pp. 6–7; §1.6, proof of Theorem 1.6.1, p. 23, and Theorem 1.6.2 and proof, pp. 23–24.
