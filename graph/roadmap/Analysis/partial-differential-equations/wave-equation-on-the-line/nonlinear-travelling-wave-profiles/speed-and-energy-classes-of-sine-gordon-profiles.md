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

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the profile equation and the rescaling.
- [Period integral for the nonlinear pendulum](../../../ordinary-differential-equations/mechanical-and-engineering-models/holonomically-constrained-mechanical-systems/period-integral-for-the-nonlinear-pendulum.md): the pendulum oscillations with energy strictly between $0$ and $2$.
- [Picard–Lindelöf theorem with an explicit existence interval](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): uniqueness of pendulum trajectories with given position and velocity.
- [Energy and global solutions of the pendulum equation](../../../ordinary-differential-equations/mechanical-and-engineering-models/holonomically-constrained-mechanical-systems/energy-and-global-solutions-of-the-pendulum-equation.md): conservation of the energy and solutions defined on all of $\mathbb R$.
- [Trajectories of the pendulum by energy level](../../../ordinary-differential-equations/mechanical-and-engineering-models/holonomically-constrained-mechanical-systems/pendulum-trajectories-by-energy-level.md): the four energy classes.

## Expansion

The conservation of the pendulum energy, the periodicity for energies strictly between $0$ and $2$, the separatrix trajectories and the unboundedness above $2$ have pages, listed above. It remains to compare the classification with the cited places in Ivrii's problems and Whitham's book.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=62), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.3, Problem 10, (2.3.22), printed p. 52. Finding the travelling waves and their possible velocities is posed as an exercise in Problem 10, with reduction to the mathematical pendulum suggested there. The travelling-profile convention is given in the introduction to Problem 9, printed p. 51. G. B. Whitham, *Linear and Nonlinear Waves*, Wiley-Interscience, 1974, §17.10, pp. 606–607, gives the pendulum reduction and the oscillatory, kink and unbounded wave branches. His unit characteristic speed corresponds to rescaling the spatial variable; the centre of oscillation changes across that speed. The constant profiles, the critical-speed case and exhaustiveness of the profile classification are derived here.
