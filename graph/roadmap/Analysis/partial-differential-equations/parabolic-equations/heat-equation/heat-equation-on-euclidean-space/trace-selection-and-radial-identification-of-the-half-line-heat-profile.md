# Trace selection and radial identification of the half-line heat profile

Among smooth real-valued functions on $x,t>0$ satisfying

$$
u_t=(xu_x)_x,\qquad u(x,t)=h\,u(hx,ht)\quad\text{for every }h>0,
$$

there is exactly one with the one-sided trace $\lim_{x\downarrow 0}u(x,t)=1/t$ for every
$t>0$. It is

$$
u(x,t)=\frac{1}{t}\exp\!\left(-\frac{x}{t}\right).
$$

No derivative at $x=0$ is prescribed. The uniqueness assertion is restricted to this similarity class.

For any smooth $u$ on the open quadrant, put $V(r,t)=u(r^2/4,t)$ for $r=2\sqrt{x}>0$.
The spatial operator becomes the radial Laplacian in two dimensions:

$$
V_{rr}(r,t)+\frac{1}{r}V_r(r,t)=\left.(xu_x)_x\right|_{x=r^2/4}\qquad (r,t>0).
$$

For the unique solution above, set $V(0,t)=1/t$ by the trace. If $y\in\mathbb R^2$ and
$\Phi(t,y)$ is the planar heat kernel of unit diffusivity and total mass one, then for every $t>0$,

$$
V(\|y\|,t)=\frac{1}{t}\exp\!\left(-\frac{\|y\|^2}{4t}\right)=4\pi\,\Phi(t,y).
$$

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) of every finite order on the open quadrant
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md) at fixed $x$ and [derivative in one variable](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Fundamental solution of the heat equation](../heat-kernel.md) in dimension two, with time as its first argument

## Proof depends on

- [Similarity reduction with the singular flux constant](similarity-reduction-with-the-singular-flux-constant.md)
- [Derivative of the logarithm on the positive half-line](../../../../ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md) and [limit of the logarithm at zero from the right](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/right-limit-of-log-at-zero.md)
- [Mean value theorem](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) for the exponential near zero
- [Regularity of the real exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/cont-diff-exp.md)
- [Chain rule in one variable](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) over the reals and [product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Laplacian in an orthonormal basis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/laplacian-as-a-sum-of-second-derivatives/an-orthonormal-basis-trace-formula.md) and [unit mass of the heat kernel](../integral-heat-kernel.md)

## Sources

The trace selection, uniqueness within the similarity class and radial identification are derived here.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=135), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), Chapter 3, Problem 13, printed p. 125, for the equation, trace and similarity setting of the exercise (not read; unverified), and §3.2.4, (3.2.18) and (3.2.24), p. 111, for the planar heat kernel (not read; unverified).
