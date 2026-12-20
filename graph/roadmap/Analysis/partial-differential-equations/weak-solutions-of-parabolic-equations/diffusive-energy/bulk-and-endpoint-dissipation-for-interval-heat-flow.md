# Bulk and endpoint losses of squared temperature on an interval

Let $L,k>0$ and let $u$ be a real classical solution of $u_t=k u_{xx}$ on $(0,L)$, with $u,u_t,u_x,u_{xx}$ continuous up to both endpoints at positive times. Write $E(t)=\int_0^L u(x,t)^2\,dx$.

- Under homogeneous Dirichlet conditions $u(0,t)=u(L,t)=0$ or homogeneous Neumann conditions $u_x(0,t)=u_x(L,t)=0$, $E$ is nonincreasing on $t>0$, and it is strictly decreasing unless $u$ is constant.
- Under the radiating Robin conditions $u_x(0,t)=a_0u(0,t)$ and $u_x(L,t)=-a_Lu(L,t)$, with $a_0,a_L>0$, $E$ is also nonincreasing on $t>0$, and both endpoints contribute to its decrease.

## Depends on

- [Space-time cylinder](../../parabolic-equations/weak-solutions-of-parabolic-equations/cylinder.md): the spatial section is the fixed interval $(0,L)$, so its endpoints do not move when differentiating with respect to time.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $E$ is the squared Lebesgue $L^2(0,L)$ norm of temperature, not its spatial integral or an assumed thermodynamic energy.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): $E(t)$ is the integral of $u(\cdot,t)^2$ over $(0,L)$.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): $u_t$ in the heat equation is the classical partial derivative in time.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): on each compact positive-time interval continuity supplies a uniform bound for $2u u_t$. Differentiate under the spatial integral and use the heat equation to get $E^\prime=2k\int_0^L uu_{xx}\,dx$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate $(uu_x)_x=u_x^2+uu_{xx}$. The boundary term before imposing a condition is $2k(u(L,t)u_x(L,t)-u(0,t)u_x(0,t))$. It is zero under Dirichlet or Neumann conditions. Under the Robin conditions, the right-end sign comes from the prescribed derivative, the left-end sign from subtraction of the lower endpoint; both contributions are losses. If the integral of the continuous square $u_x^2$ vanishes, $u$ is constant in space. A zero value trace or a positive endpoint loss then forces this constant to be zero, whereas Neumann data permit every constant.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=134), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 3, Problem 10(b)–(c), (8)–(10) and the hint, printed p. 124. The decrease of the squared-temperature integral for homogeneous Dirichlet or Neumann data and the losses at the two radiating Robin endpoints are posed as an exercise in Problem 10(b)–(c), printed p. 124. Remark 3.P.1 there distinguishes this integral from physical energy.
