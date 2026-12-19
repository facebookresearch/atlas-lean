# Decaying travelling waves for two cubic wave equations

For $s\in\{-1,1\}$ consider the real equation

$$u_{tt}-u_{xx}+s(u-2u^3)=0\qquad (x,t\in\mathbb R).$$

Seek a nonzero solution $u(x,t)=F(x-vt)$ with $F\in C^2(\mathbb R)$ and $F(\xi)\to0$ at both ends of the real line. For $s=1$ these waves exist exactly for $|v|<1$; for $s=-1$ they exist exactly for $|v|>1$. In the applicable range all their profiles are

$$F(\xi)=\eta\,\operatorname{sech}\!\left(\frac{\xi-a}{\sqrt{|1-v^2|}}\right),\qquad a\in\mathbb R,\quad\eta\in\{-1,1\},$$

where $\operatorname{sech} y=1/\cosh y$. At $v=1$ or $v=-1$ neither equation has a nonzero profile tending to zero at both ends.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A good expansion links:

- Reduction of the travelling-wave ansatz $u(x,t)=F(x-vt)$ to a second-order ordinary differential equation for $F$.
- Nonexistence at $|v|=1$: a continuous profile with values in a finite set is constant.
- The conserved quantity of the profile equation, and its value zero for a profile tending to zero at one end.
- Nonexistence of decaying profiles on the side of $|v|=1$ where the equation has the wrong sign.
- The profiles $\pm\operatorname{sech}((\xi-a)/\sqrt{|1-v^2|})$ solve the profile equation, from $\operatorname{sech}'=-\operatorname{sech}\tanh$ and $\tanh'=\operatorname{sech}^2$.
- Every nonzero decaying profile is a translate of one of these, by uniqueness for the first-order equation given by the conserved quantity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=62), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.3, Problem 11, (2.3.23)–(2.3.24), printed p. 52, for the two equations; the introduction to Problem 9, p. 51, for the convention that a soliton is a nonzero travelling profile tending to zero at both spatial infinities.

The main result is derived here.
