# Cottrell equation

After a potential step fixes the surface concentration of a diffusing reactant, semi-infinite planar diffusion gives a current proportional to $t^{-1/2}$: $I(t)=neA(c_0-c_1)\sqrt{D/(\pi t)}$.

Let a reactant with diffusion coefficient $D>0$ and initial uniform number concentration $c_0$ fill the
half-space $x>0$ in front of a planar electrode of area $A>0$ at $x=0$, and let a potential step at $t=0$ fix
the surface concentration at $c_1$ for $t>0$, the electrode reaction transferring $n>0$ electrons per reactant.
With the [error-function profile](potential-step-error-function-profile.md)

$$c(x,t)=c_1+(c_0-c_1)\operatorname{erf}\!\Big(\frac{x}{2\sqrt{Dt}}\Big),$$

the current carried by the diffusive flux of reactant into the electrode, $I(t)=neAD\,\partial_xc(0^+,t)$
(positive when the reactant is consumed, $c_0>c_1$), is

$$I(t)=neA\,(c_0-c_1)\sqrt{\frac{D}{\pi t}}\qquad(t>0).$$

For $c_1\ne c_0$, $|I(t)|\to\infty$ as $t\to0^+$ (an artefact of an instantaneous step) and $|I|$ decays as $t^{-1/2}$;
for $c_1=c_0$ the current is zero, and $c_1=0$ gives the diffusion-limited current of a potential step.

## Context

Graduate electrochemistry. Chronoamperometry (and the related potentiostatic intermittent titration technique) uses the $t^{-1/2}$ law to measure diffusion coefficients in battery electrodes.

## Depends on

- [The error-function profile of a potential step](potential-step-error-function-profile.md)
- [Error function](../../../Biology/mathematical-neuroscience/siegert-mean-first-passage-formula/erf.md)

## Proof depends on

- [The error-function profile of a potential step](potential-step-error-function-profile.md)
- [Erfc Profile xderiv value](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-profile-xderiv-value.md)
- [Derivative of the complementary error function](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/erfc-deriv.md)
- [Has Deriv At erfc](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/has-deriv-at-erfc.md)
- [The Gaussian integral equals √π](../../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/gaussian-moment-zero.md)

## Proof outline

Only the surface flux is left to compute. The spatial derivative of the constant-surface-concentration profile, evaluated at $x=0$ with $D>0$ and $t>0$, gives

$$\partial_xc(0^+,t)=\frac{c_0-c_1}{\sqrt{\pi Dt}},$$

since the derivative of $\operatorname{erfc}$ at $0$ is $-2/\sqrt\pi$ and the inner derivative contributes $1/\sqrt{4Dt}$, the sign flipping with $\operatorname{erf}=1-\operatorname{erfc}$. Multiplying by $neAD$ gives $neA(c_0-c_1)\sqrt{D/(\pi t)}$. The factor $\sqrt\pi$ enters through the normalization of the error function, which is where the Gaussian integral is used.

## Sources

- M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014, lecture notes, Lecture 19: Transient diffusion, Sec. 2.1 (Cottrell equation: boundary conditions, error-function solution and current). [Lecture PDF](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec19.pdf); [course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/)
