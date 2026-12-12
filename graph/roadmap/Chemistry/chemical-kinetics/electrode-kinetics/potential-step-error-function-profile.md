# The error-function profile of a potential step

A potential step that fixes the surface concentration of a diffusing reactant leaves the error-function profile behind it, and that profile is a bounded, smooth solution of the diffusion equation on the open quadrant.

Let a reactant with diffusion coefficient $D>0$ and initial uniform number concentration $c_0$ fill the half-space $x>0$ in front of a planar electrode at $x=0$, and let a potential step at $t=0$ fix the surface concentration at $c_1$ for $t>0$. The profile is

$$c(x,t)=c_1+(c_0-c_1)\operatorname{erf}\!\Big(\frac{x}{2\sqrt{Dt}}\Big).$$

**Claim.** For $D>0$ this $c$ is bounded and $C^{2,1}$ on $(0,\infty)\times(0,\infty)$ and satisfies

$$\partial_tc=D\,\partial_x^2c\ (x>0,\ t>0),\qquad \lim_{t\to0^+}c(x,t)=c_0\ (x>0),\qquad \lim_{x\to0^+}c(x,t)=c_1\ (t>0).$$

The data are incompatible at the corner $(0,0)$ when $c_1\ne c_0$, so no continuity is claimed there.

## Depends on

- [Error function](../../../Biology/mathematical-neuroscience/siegert-mean-first-passage-formula/erf.md)

## Proof depends on

- [Constant-surface-concentration diffusion profile](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-profile.md)
- [The error-function profile solves the diffusion equation](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-profile-pde.md)
- [The half-line profile starts from an empty medium](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-profile-initial.md)
- [The complementary-error-function profile holds the surface concentration](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-profile-surface.md)
- [Erfc Profile xderiv value](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-profile-xderiv-value.md)
- [Erfc Profile xxderiv value](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-profile-xxderiv-value.md)
- [Time derivative of the erfc profile](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-profile-tderiv-value.md)
- [The complementary error function at zero](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-zero.md)
- [The complementary error function is nonnegative on \[0, ∞)](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-nonneg.md)
- [The complementary error function is strictly decreasing](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-strict-anti.md)

## Proof outline

The whole claim is the constant-surface-concentration profile of the Fick-diffusion pages, shifted. Writing $\operatorname{erfcProfile}(c_s,D,x,t)=c_s\operatorname{erfc}\big(x/\sqrt{4Dt}\big)$ and using $\sqrt{4Dt}=2\sqrt{Dt}$ with $\operatorname{erf}=1-\operatorname{erfc}$,

$$c=c_0+\operatorname{erfcProfile}(c_1-c_0,D,x,t),$$

so every assertion transfers from that profile, the added constant $c_0$ changing no derivative. The diffusion equation is the profile's own; the limit $c_0$ as $t\to0^+$ at each $x>0$ is the empty-medium limit of the profile added to $c_0$; the surface value $c_1$ at $x=0$, with the continuity that comes from the spatial derivative, gives the limit as $x\to0^+$. Boundedness follows from $0\le\operatorname{erfc}\le1$ on $[0,\infty)$, and the explicit second spatial and first time derivatives give the regularity.

## Remarks

Uniqueness is not claimed: that this profile is the only bounded solution with these pointwise data needs a uniqueness theorem for the heat equation on the half-line with Dirichlet data discontinuous at the corner. The odd reflection of $c-c_1$ has a jump at $x=0$ when $c_1\ne c_0$, so the energy argument for continuous data does not apply.

## Sources

- M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014, lecture notes, Lecture 19: Transient diffusion, Sec. 2.1 (the boundary conditions and the error-function solution). [Lecture PDF](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec19.pdf); [course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/)
