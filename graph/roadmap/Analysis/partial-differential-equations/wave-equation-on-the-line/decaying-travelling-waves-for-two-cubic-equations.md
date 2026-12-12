# Decaying travelling waves for two cubic wave equations

For $s\in\{-1,1\}$ consider the real equation

$$u_{tt}-u_{xx}+s(u-2u^3)=0\qquad (x,t\in\mathbb R).$$

Seek a nonzero solution $u(x,t)=F(x-vt)$ with $F\in C^2(\mathbb R)$ and $F(\xi)\to0$ at both ends of the real line. For $s=1$ these waves exist exactly for $|v|<1$; for $s=-1$ they exist exactly for $|v|>1$. In the applicable range all their profiles are

$$F(\xi)=\eta\,\operatorname{sech}\!\left(\frac{\xi-a}{\sqrt{|1-v^2|}}\right),\qquad a\in\mathbb R,\quad\eta\in\{-1,1\},$$

where $\operatorname{sech} y=1/\cosh y$. At $v=1$ or $v=-1$ neither equation has a nonzero profile tending to zero at both ends.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md): the wave operator is $\partial_t^2-\partial_x^2$; here the forcing at a point is the prescribed function $-s(u-2u^3)$ of the wave value.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the profile is twice continuously differentiable on the full line, so the substitution and first integral are classical even at zeros or turning points.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): substitution gives $(1-v^2)F^{\prime\prime}=s(F-2F^3)$. If $|v|=1$ the image of the continuous profile lies in the finite zero set of $F-2F^3$, so decay forces the constant zero. Otherwise put $d=(1-v^2)/s$. Multiplying the differential equation by $2F^\prime$ shows that $d(F^\prime)^2-F^2+F^4$ is constant; this step never divides by $F$ or $F^\prime$.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): for each large integer $j$ some $\xi_j\in(j,j+1)$ satisfies $F^\prime(\xi_j)=F(j+1)-F(j)$. Decay makes both $F(\xi_j)$ and $F^\prime(\xi_j)$ tend to zero, so the constant vanishes. If $d<0$, the identity $d(F^\prime)^2=F^2(1-F^2)$ forbids all values with $0<|F|<1$. By continuity no nonzero decaying profile can avoid all those values.
- [Picard–Lindelöf theorem with an explicit existence interval](../../ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md): if $d>0$, the nonzero continuous function $|F|$ tending to zero at both ends attains a positive maximum at some $a$. There $F^\prime(a)=0$ and the first integral forces $F(a)=\eta=\pm1$. The proposed profile has these initial data and solves the ODE by $(\operatorname{sech} y)^{\prime\prime}=\operatorname{sech}y-2\operatorname{sech}^3y$. The profile system $(F,F^\prime)^\prime=(F^\prime,(F-2F^3)/d)$ has a smooth right-hand side, so uniqueness at each point identifies the two entire profiles. In the permitted range $d=|1-v^2|$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=62), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.3, Problem 11(b), (2.3.23)–(2.3.24), printed p. 52. Finding the solitons and their speeds is posed as an exercise in Problem 11(b); the introduction to Problem 9, p. 51, specifies a nonzero travelling profile tending to zero at both spatial infinities. The travelling-coordinate reduction and first-integral method are illustrated in §2.1.B, pp. 36–37.
