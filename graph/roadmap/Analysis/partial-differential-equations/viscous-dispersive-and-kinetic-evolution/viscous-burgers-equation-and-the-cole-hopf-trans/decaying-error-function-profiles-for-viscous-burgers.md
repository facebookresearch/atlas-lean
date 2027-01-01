# Decaying error-function profiles for viscous Burgers flow

Consider $u_t+uu_x=u_{xx}$ on the line at $t>0$, and put $u(x,t)=t^{-1/2}\phi(x/\sqrt t)$. On the branch with zero integration constant, the profile equation is $2\phi'=-\xi\phi+\phi^2$. Its real smooth solutions on the whole real line that tend to zero at both ends are the zero profile and

$$\phi_D(\xi)=-\frac{2e^{-\xi^2/4}}{\sqrt\pi\,[D+\operatorname{erf}(\xi/2)]},\qquad D\in\mathbb R,\quad |D|>1,$$

where $\operatorname{erf}(z)=2\pi^{-1/2}\int_0^z e^{-v^2}\,dv$. Each of these profiles gives a classical solution for positive time. No assertion is made here about other integration constants.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [The real solutions on the whole line of the zero-constant viscous Burgers profile equation $2\phi'=-\xi\phi+\phi^2$ are zero and the error-function profiles $\phi_D$ with $|D|\ge1$](global-solutions-of-the-zero-constant-burgers-profile-equation.md), for the global solutions of the profile equation.
- [An error-function profile $\phi_D$ with $|D|\ge1$ tends to zero at both ends of the line exactly when $|D|>1$](decay-of-error-function-profiles-at-both-ends.md), for the decay condition $|D|>1$.
- [A $C^2$ solution of the zero-constant profile equation gives a classical viscous Burgers solution $t^{-1/2}\phi(x/\sqrt t)$ at positive times](zero-constant-profiles-give-classical-burgers-solutions.md), for the classical solutions at positive times.
- [Profile equation for a viscous Burgers dilation](profile-equation-for-a-viscous-burgers-dilation.md), for the reduction of the equation to the profile equation, with an arbitrary integration constant; this page assumes it is zero.
- [Complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc.md), for the error function $\operatorname{erf}=1-\operatorname{erfc}$.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md), for uniqueness of the zero solution of a linear equation $w'=hw$ with $h$ continuous.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Expansion

- Settle the three lemma pages linked first under `## Proof depends on`; they are own results whose derivations are given with the change that adds them.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.4, (3.B.7)–(3.B.9), printed pp. 117–118, for the setting: the similarity form $u=t^{-1/2}\phi(x/\sqrt t)$ of the viscous Burgers equation and its profile equation with zero integration constant; the error-function convention is given after (3.1.12), p. 102. The main result is derived here.
