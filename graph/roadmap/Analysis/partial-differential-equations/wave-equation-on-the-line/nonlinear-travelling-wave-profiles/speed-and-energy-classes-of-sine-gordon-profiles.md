# Speeds and energy levels of sine–Gordon travelling waves

Fix $c>0$ in $u_{tt}-c^2u_{xx}+\sin u=0$ on the line. Write a travelling wave as $u(x,t)=F(x-vt)$ with a real $C^2$ profile on all of $\mathbb R$; the values of $F$ are not identified modulo $2\pi$. At $v=\pm c$ the only profiles are constants in $\pi\mathbb Z$. Every other speed, including zero, admits nonconstant bounded profiles.

For $v^2\ne c^2$, put $a=\sqrt{|v^2-c^2|}$ and write $F(\xi)=\delta+\theta(\xi/a)$, with $\delta=0$ when $v^2>c^2$ and $\delta=\pi$ when $v^2<c^2$. The profiles are exactly the trajectories of $\theta''+\sin\theta=0$ in the rescaled coordinate $s=\xi/a$. Their energy $E=\tfrac12(\theta')^2+1-\cos\theta$ distinguishes the following cases:

- $E=0$: constant profiles with $\theta\in2\pi\mathbb Z$.
- $0<E<2$: periodic oscillations about an even multiple of $\pi$.
- $E=2$: constants at odd multiples of $\pi$, and profiles connecting two consecutive such constants. Up to translation in $s$, the nonconstant ones are $\theta(s)=2j\pi-\pi+4\arctan(e^{\pm s})$ for $j\in\mathbb Z$.
- $E>2$: strictly monotone trajectories unbounded in both time directions of the pendulum, so these do not give bounded real profiles.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](../classical-solution-of-the-wave-equation-on-the-line.md): the equation here adds the restoring term $\sin u$ to the constant-speed wave operator. A profile solves the equation pointwise for every $x,t$.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the two derivatives of $F$ are classical derivatives in the one variable $\xi=x-vt$.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): substitution gives $(v^2-c^2)F^{\prime\prime}+\sin F=0$. At equality of the squared speeds the image lies in the discrete set $\pi\mathbb Z$ and continuity forces a constant. Otherwise the change of scale divides out the magnitude of the second-derivative coefficient, and $\sin(\theta+\pi)=-\sin\theta$ removes its negative sign. Multiplication by $\theta^\prime$ gives the conserved energy.
- [Period integral for the nonlinear pendulum](../../../ordinary-differential-equations/mechanical-and-engineering-models/holonomically-constrained-mechanical-systems/period-integral-for-the-nonlinear-pendulum.md): for $0<E<2$, shift by $2j\pi$ and let $A=\arccos(1-E)\in(0,\pi)$. The two turning points are $-A,A$. The travel time from zero to $A$ is the integral of $[2(\cos\theta-\cos A)]^{-1/2}$; it is finite because the difference has a simple zero at $A$. Reflection at the turning points produces an oscillation with four such quarter periods. At $E=0$ both nonnegative terms in the energy vanish. For $E>2$, $|\theta^\prime|\ge\sqrt{2(E-2)}$, so a trajectory cannot reverse or remain bounded.
- [Picard–Lindelöf theorem with an explicit existence interval](../../../ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md): the pendulum system $(\theta,\omega)^\prime=(\omega,-\sin\theta)$ has unique solutions, global since its acceleration is bounded. At $E=2$, reaching an odd multiple of $\pi$ would give zero velocity and hence the constant solution. Between consecutive odd multiples, shift $\theta$ into $(-\pi,\pi)$; there $\theta^\prime=\pm2\cos(\theta/2)$. The displayed arctangent profile has these velocities everywhere and covers that entire interval. By translation it matches any admissible position and velocity, so uniqueness exhausts this energy level.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=62), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.3, Problem 10, (2.3.22), printed p. 52. Finding the travelling waves and their possible velocities is posed as an exercise in Problem 10, with reduction to the mathematical pendulum suggested there. The travelling-profile convention is given in the introduction to Problem 9, printed p. 51.
