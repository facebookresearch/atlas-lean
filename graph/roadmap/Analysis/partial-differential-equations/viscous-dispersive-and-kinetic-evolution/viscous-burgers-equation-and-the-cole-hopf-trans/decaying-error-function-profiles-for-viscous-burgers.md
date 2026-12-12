# Decaying error-function profiles for viscous Burgers flow

Consider $u_t+uu_x=u_{xx}$ on the line at $t>0$, and put $u(x,t)=t^{-1/2}\phi(x/\sqrt t)$. On the branch with zero integration constant, the profile equation is $2\phi'=-\xi\phi+\phi^2$. Its real smooth solutions on the whole real line that tend to zero at both ends are the zero profile and

$$\phi_D(\xi)=-\frac{2e^{-\xi^2/4}}{\sqrt\pi\,[D+\operatorname{erf}(\xi/2)]},\qquad D\in\mathbb R,\quad |D|>1,$$

where $\operatorname{erf}(z)=2\pi^{-1/2}\int_0^z e^{-v^2}\,dv$. Each of these profiles gives a classical solution for positive time. No assertion is made here about other integration constants.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): space and time derivatives are classical and taken at positive time.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): using the real chain rule, the PDE reduces to $\phi^{\prime\prime}=-(\xi\phi)^\prime/2+\phi\phi^\prime$. Integrating with zero constant gives the stated first-order equation; differentiating it gives back the PDE. Set $w=e^{\xi^2/4}\phi$. Then $w^\prime=e^{-\xi^2/4}w^2/2$. If $w$ vanishes at one point, it vanishes identically: with $h=e^{-\xi^2/4}w/2$, the linear equation $w^\prime=h w$ gives $(w\exp(-\int_0^\xi h))^\prime=0$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for a nonzero solution $w$ never vanishes, so $(1/w)^\prime=-e^{-\xi^2/4}/2$. Integration gives $1/w=-\sqrt\pi[D+\operatorname{erf}(\xi/2)]/2$, with a real constant $D$. Conversely the reciprocal of this expression solves the equation wherever the denominator is nonzero.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): the error function is strictly increasing from $-1$ to $1$ by positivity, evenness and the Gaussian integral. Hence $|D|>1$ keeps the denominator bounded away from zero and gives decay; $|D|<1$ produces a finite pole. For $D=-1$ and $z=\xi/2>0$, $1-\operatorname{erf}(z)\le e^{-z^2}/(z\sqrt\pi)$, by bounding $1$ by $v/z$ in the integral from $z$ to infinity. The profile therefore grows in magnitude at least as $2z$ there. Oddness of the error function gives the other endpoint case $D=1$ at negative infinity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.4, (3.B.7)–(3.B.9), printed p. 117, and the Bernoulli integration on p. 118; the error-function convention is given after (3.1.12), p. 102.
