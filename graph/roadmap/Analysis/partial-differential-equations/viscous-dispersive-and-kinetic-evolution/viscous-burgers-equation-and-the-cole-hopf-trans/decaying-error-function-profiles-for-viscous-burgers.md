# Decaying error-function profiles for viscous Burgers flow

Consider $u_t+uu_x=u_{xx}$ on the line at $t>0$, and put $u(x,t)=t^{-1/2}\phi(x/\sqrt t)$. On the branch with zero integration constant, the profile equation is $2\phi'=-\xi\phi+\phi^2$. Its real smooth solutions on the whole real line that tend to zero at both ends are the zero profile and

$$\phi_D(\xi)=-\frac{2e^{-\xi^2/4}}{\sqrt\pi\,[D+\operatorname{erf}(\xi/2)]},\qquad D\in\mathbb R,\quad |D|>1,$$

where $\operatorname{erf}(z)=2\pi^{-1/2}\int_0^z e^{-v^2}\,dv$. Each of these profiles gives a classical solution for positive time. No assertion is made here about other integration constants.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Expansion

A good expansion links:

- the reduction of the viscous Burgers equation to the profile equation with zero integration constant (main has it as "Profile equation for a viscous Burgers dilation" in this folder)
- the error function and its limits $\pm1$ at $\pm\infty$ (the [complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc.md) page covers $1-\operatorname{erf}$)
- uniqueness for $w'=hw$ with $h$ continuous: a solution that vanishes at one point vanishes everywhere

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.4, (3.B.7)–(3.B.9), printed pp. 117–118, for the setting: the similarity form $u=t^{-1/2}\phi(x/\sqrt t)$ of the viscous Burgers equation and its profile equation with zero integration constant; the error-function convention is given after (3.1.12), p. 102. The main result is derived here.
