# Duhamel formula for a heat solution multiplied by a cutoff

Let $U\subseteq\mathbb R^n$ be open, $T>0$ and $U_T=U\times(0,T]$. Let $u:U_T\to\mathbb R$ be smooth with $\partial_s u=\Delta_y u$. Fix [backward cylinders $Q_\rho$ and a cutoff $\eta$](cutoffs-on-backward-heat-cylinders.md) with top centre $(x_0,t_0)$ and $Q_r\subseteq U_T$. On $U\times(0,t_0]$ put

$$
v=\eta u,\qquad
f=u(\partial_s\eta-\Delta_y\eta)-2\nabla_y u\cdot\nabla_y\eta,
$$

where $\nabla_y$ and $\Delta_y$ act only in space. Extend both functions by zero to the rest of $\mathbb R^n\times[0,t_0]$.

Then $v$ is bounded, $v(\cdot,0)=0$ and $(\partial_s-\Delta_y)v=f$ on $\mathbb R^n\times(0,t_0]$. At each $(x,t)\in Q_{r/2}$,

$$
u(x,t)=v(x,t)=\int_0^t\!\int_{\mathbb R^n}G_{x,t}(y,s)\,f(y,s)\,dy\,ds,
$$

where the time integration is over $0<s<t$ and the heat kernel of diffusivity one is

$$
G_{x,t}(y,s)=(4\pi(t-s))^{-n/2}\exp\!\left(-\frac{\|x-y\|^2}{4(t-s)}\right).
$$

## Depends on

- [Cutoffs on backward heat cylinders](cutoffs-on-backward-heat-cylinders.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Gradient of a scalar function](../../../../real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Fundamental solution of the heat equation](../heat-kernel.md): $G_{x,t}(y,s)=\Phi(t-s,x-y)$ for $s<t$.
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Duhamel formula for the forced heat equation on Euclidean space](../heat-equation-on-euclidean-space/duhamel-formula-for-the-forced-heat-equation.md): zero initial data, with time rescaled from diffusivity $1/2$ to $1$.
- [The heat kernel is positive](../heat-kernel-pos.md)
- [The heat kernel has total mass one](../integral-heat-kernel.md)
- [Whole-space maximum principle under a one-sided Gaussian bound](../heat-equation-on-euclidean-space/whole-space-maximum-principle-under-gaussian-growth.md): uniqueness for bounded solutions on a finite strip, with the same time rescaling.

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), [*Parabolic Partial Differential Equations*](https://home.mathematik.uni-freiburg.de/schikorra/PDEIIWS16/pde2.pdf#page=23), 23 June 2017, §1.6, proof of Theorem 1.6.1, p. 23 (smooth case, equation for $v$ and first integral for $v$); §1.2, Definition 1.2.1, p. 8, (1.2.10) and Theorem 1.2.5, pp. 10–12 (kernel and zero initial data); §1.4, Theorem 1.4.7, p. 19 (uniqueness).
