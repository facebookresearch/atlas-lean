# Weak solutions of the one-dimensional heat equation

Let $\Omega=(0,1)$, $I=(t_0,t_1)$ with $t_0<t_1$ finite, and use Lebesgue measure on each interval. Let $\kappa$ be a measurable real coefficient on $I\times\Omega$ with $0<\kappa_{\min}\le\kappa\le\kappa_{\max}$ almost everywhere, where the bounds are constants. The variables are nondimensional.

**Heat equation with square-integrable forcing.** Evans, *Partial Differential Equations*, 2nd ed., Sections 7.1.1–7.1.2 (not read; unverified), is cited in the [Weak formulation of a second-order linear parabolic initial-boundary-value problem](parabolic-galerkin-regularity-and-semigroups/weak-formulation-of-linear-parabolic-ibvp.md) and [Galerkin energy estimates, existence and uniqueness for linear parabolic PDEs](parabolic-galerkin-regularity-and-semigroups/parabolic-galerkin-energy-estimates-and-existence.md) pages for the following claim, written here for one spatial dimension with time measured from $t_0$: for $u_0\in L^2(\Omega)$ and $f\in L^2(I;L^2(\Omega))$, the problem

$$
u_t=(\kappa u_x)_x+f,\qquad u(t_0)=u_0,
$$

with zero boundary values in the $H^1_0(\Omega)$ sense has a unique weak solution $u\in L^2(I;H^1_0(\Omega))$ with distributional time derivative $u_t\in L^2(I;H^{-1}(\Omega))$ and a continuous $L^2(\Omega)$-valued representative attaining $u_0$ at $t_0$.

Here $H^{-1}(\Omega)$ is the continuous dual of $H^1_0(\Omega)$. In this formulation, for almost every $t\in I$ and every $v\in H^1_0(\Omega)$,

$$
\langle u_t(t),v\rangle+\int_\Omega\kappa(t,x)u_x(t,x)v_x(x)\,dx=(f(t),v)_{L^2(\Omega)},
$$

where subscripts $x$ denote weak spatial derivatives.

**Choice of coefficient.** There is a product-measurable representative $K$ of $\kappa$ with

$$
\kappa_{\min}\le K(t,x)\le\kappa_{\max}\quad\text{for every }(t,x)\in I\times\Omega.
$$

Here $K=\kappa$ almost everywhere on the rectangle. Outside a single null set of times, $K(t,\cdot)=\kappa(t,\cdot)$ almost everywhere on $\Omega$ and, for all real $a,b\in L^2(\Omega)$,

$$
\int_\Omega K(t,x)a(x)b(x)\,dx=\int_\Omega\kappa(t,x)a(x)b(x)\,dx.
$$

For every real $G\in L^2(I\times\Omega)$ and every $\tau\in[t_0,t_1]$, the integrals of $K|G|^2$ and $\kappa|G|^2$ over $(t_0,\tau)\times\Omega$ also agree.

## Depends on

- [Sobolev space $H^1_0(U)$](../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md) for the zero boundary condition.
- [Dual Sobolev space H^{-1}(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/dual-sobolev-space-h-minus-one.md) for the time derivative and its pairing with a test function.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for square-integrable functions and trajectories.
- [Has Distributional Time Deriv](parabolic-galerkin-regularity-and-semigroups/has-distributional-time-deriv.md) and [Is Continuous Representative](parabolic-galerkin-regularity-and-semigroups/is-continuous-representative.md) for the time derivative and the trace, with time measured from $t_0$.
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) for the coefficient on the rectangle.

## Proof depends on

- [A measurable representative with values in a prescribed set](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-representative-with-prescribed-range.md) with target $[\kappa_{\min},\kappa_{\max}]$.
- [Almost everywhere equality on a product passes to almost every section](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/almost-everywhere-equality-on-sections.md) with time as the first coordinate and space as the second.
- [Lions–Magenes continuity and energy identity for Bochner–Sobolev spaces](parabolic-galerkin-regularity-and-semigroups/bochner-sobolev-lions-magenes-continuity.md) for continuity in $L^2$ and differentiation of the squared norm.

## Expansion

**Dual forcing remains to be established.** Supply existence and uniqueness for the same interval, coefficient, homogeneous Dirichlet boundary condition and initial data when $f\in L^2(I;H^{-1}(\Omega))$. The required solution space is $L^2(I;H^1_0(\Omega))$ with $u_t\in L^2(I;H^{-1}(\Omega))$. Replace the spatial inner product on the right of the weak equation by the dual pairing $\langle f(t),v\rangle_{H^{-1},H^1_0}$.

Establish a continuous $L^2(\Omega)$-valued representative on $[t_0,t_1]$ attaining $u_0$ at $t_0$. For this representative, prove the following energy identity for every $\tau\in[t_0,t_1]$:

$$
\frac12\|u(\tau)\|_{L^2}^2+\int_{t_0}^{\tau}\int_\Omega\kappa|u_x|^2\,dx\,dt
=\frac12\|u_0\|_{L^2}^2+\int_{t_0}^{\tau}\langle f,u\rangle_{H^{-1},H^1_0}\,dt.
$$

Reuse an upstream parabolic existence and uniqueness theorem with compatible forcing and trace hypotheses rather than repeating a Galerkin or Lions proof. The coefficient representative addresses pointwise ellipticity, not the extension of the forcing class. Check compatibility of the coefficient specialization, initial trace and energy identity separately, and restore physical scales separately. The [Uniqueness of weak solutions of `∂ₜu = ∂ₓ(κ ∂ₓu) + F` on `(0, 1)`](../../../../EarthScience/not-yet-classified/weak-parabolic/weak-parabolic-unique.md) result assumes the homogeneous energy identity and does not supply existence.

## Sources

- L. C. Evans, [*Partial Differential Equations*](https://doi.org/10.1090/gsm/019), 2nd edition, American Mathematical Society, 2010, Section 7.1.1, pp. 371–374, and Section 7.1.2, Theorems 2, 3 and 4, pp. 375–381 (not read; unverified).
- The coefficient replacement and the two integral equalities are derived here from the two Mathlib results on representatives and sections.
