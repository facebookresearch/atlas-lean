# Cottrell equation

After a potential step fixes the surface concentration of a diffusing reactant, semi-infinite planar diffusion gives the error-function profile and a current proportional to $t^{-1/2}$: $I(t)=neA(c_0-c_1)\sqrt{D/(\pi t)}$.

Let a reactant with diffusion coefficient $D>0$ and initial uniform number concentration $c_0$ fill the
half-space $x>0$ in front of a planar electrode of area $A$ at $x=0$, and let a potential step at $t=0$ fix
the surface concentration at $c_1$ for $t>0$, the electrode reaction transferring $n>0$ electrons per reactant, with $A>0$.
Then the error-function profile

$$c(x,t)=c_1+(c_0-c_1)\operatorname{erf}\!\Big(\frac{x}{2\sqrt{Dt}}\Big)$$

is bounded and $C^{2,1}$ on $(0,\infty)\times(0,\infty)$ and solves

$$\partial_tc=D\,\partial_x^2c\ (x>0,\ t>0),\qquad \lim_{t\to0^+}c(x,t)=c_0\ (x>0),\qquad \lim_{x\to0^+}c(x,t)=c_1\ (t>0)$$

(the data are incompatible at the corner $(0,0)$ when $c_1\ne c_0$, so no continuity there is required), and the current carried by the diffusive flux of reactant into the electrode, $I(t)=neAD\,\partial_xc(0^+,t)$
(positive when the reactant is consumed, $c_0>c_1$), is

$$I(t)=neA\,(c_0-c_1)\sqrt{\frac{D}{\pi t}}\qquad(t>0).$$

For $c_1\ne c_0$, $|I(t)|\to\infty$ as $t\to0^+$ (an artefact of an instantaneous step) and $|I|$ decays as $t^{-1/2}$;
for $c_1=c_0$ the current is zero, and $c_1=0$ gives the diffusion-limited current of a potential step.

## Context

Graduate electrochemistry. Chronoamperometry (and the related potentiostatic intermittent titration technique) uses the $t^{-1/2}$ law to measure diffusion coefficients in battery electrodes.

## Depends on

- [Error function](../../../Biology/mathematical-neuroscience/stochastic-neurons-and-spike-train-statistics/siegert-mean-first-passage-formula/erf.md)

## Proof depends on

- [Fundamental solution of the heat equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md)
- [The Gaussian integral equals √π](../../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/gaussian-moment-zero.md)

## Expansion

Proof idea (Lecture 19, Sec. 2.1, which calls the profile the exact solution): $\partial_xc=2(c_0-c_1)\Phi(Dt,x)$ with $\Phi$ the one-dimensional heat kernel, so $c$ solves the heat equation, $\operatorname{erf}(z)\to1$ as $z\to+\infty$ and $\operatorname{erf}(0)=0$ give the two limits, and $\partial_x\operatorname{erf}(x/2\sqrt{Dt})|_{x=0}=1/\sqrt{\pi Dt}$ gives the current. Most of the statement reuses the Fick diffusion pages linked below, where `CondensedMatter.Diffusion.erfc x` is $1-\frac{2}{\sqrt\pi}\int_0^xe^{-s^2}\,ds$, so $\operatorname{erf}=1-\operatorname{erfc}$ for the linked error function; `hasDerivAt_erfc` gives the derivative $-\frac{2}{\sqrt\pi}e^{-x^2}$ of $\operatorname{erfc}$ at every $x$, and `erfc_tendsto_atTop` gives $\operatorname{erfc}(x)\to0$ as $x\to+\infty$, which are the derivative $\frac{2}{\sqrt\pi}e^{-z^2}$ of $\operatorname{erf}$ and its limit $1$. The linked constant-surface-concentration profile `erfcProfile cs D x t` is $c_s\operatorname{erfc}(x/\sqrt{4Dt})$, and since $\sqrt{4Dt}=2\sqrt{Dt}$ the profile here is $c=c_0+\mathrm{erfcProfile}(c_1-c_0,D,x,t)$. For $D>0$ and $t>0$: `erfcProfile_pde` gives the heat equation (the added constant $c_0$ changes no derivative); `erfcProfile_initial` gives the limit $c_0$ as $t\to0^+$ for each $x>0$; `erfcProfile_surface` gives the value $c_1$ at $x=0$, and the continuity that comes with `erfcProfile_xderiv_value` turns it into the limit as $x\to0^+$; `erfcProfile_xderiv_value` at $x=0$ gives $\partial_xc(0,t)=(c_0-c_1)/\sqrt{\pi Dt}$, hence the current; `erfc_zero`, `erfc_strictAnti` and `erfc_nonneg` give $0\le\operatorname{erfc}\le1$ on $[0,\infty)$, hence boundedness; and `erfcProfile_xxderiv_value` and `erfcProfile_tderiv_value` give the explicit second spatial and time derivatives from which the stated regularity is read off. Reuse the [Fick diffusion pages](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/README.md), including the [derivative of the complementary error function](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/has-deriv-at-erfc.md), its [limit at infinity](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-tendsto-at-top.md), and the [constant-surface-concentration profile](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile.md), with the hypotheses above rather than adding duplicate prerequisites. That the profile is the only bounded solution with these pointwise data is not part of this page: it would need a uniqueness theorem for the heat equation on the half-line with Dirichlet data that are discontinuous at the corner, which the graph does not have (the existing whole-line results assume continuous initial data, and the odd reflection of $c-c_1$ has a jump at $x=0$ when $c_1\ne c_0$).

## Sources

- M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014, lecture notes, Lecture 19: Transient diffusion, Sec. 2.1 (Cottrell equation: boundary conditions, error-function solution and current). [Lecture PDF](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec19.pdf); [course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/)
