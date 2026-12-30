# Trajectories of the pendulum by energy level

Let $\theta\colon\mathbb R\to\mathbb R$ solve $\theta''+\sin\theta=0$, with the constant [energy](energy-and-global-solutions-of-the-pendulum-equation.md) $E=\frac12(\theta')^2+1-\cos\theta\ge0$.

1. If $E=0$, then $\theta$ is a constant in $2\pi\mathbb Z$.
2. If $0<E<2$, let $a\in(0,\pi)$ with $1-\cos a=E$. Then there is a $j\in\mathbb Z$ with $|\theta(s)-2\pi j|\le a$ for all $s$, and $\theta$ is periodic: up to a translation in $s$, the reflection $\theta\mapsto-\theta$ and a shift by $2\pi j$, it is the motion released from rest at $a$, with the period $T(a)$ of the [period integral](period-integral-for-the-nonlinear-pendulum.md) for $g/L=1$.
3. If $E=2$, then either $\theta$ is a constant in $\pi+2\pi\mathbb Z$, or there are $j\in\mathbb Z$, a sign and $s_1\in\mathbb R$ with

    $$
    \theta(s)=2j\pi-\pi+4\arctan\bigl(e^{\pm(s-s_1)}\bigr)\qquad(s\in\mathbb R),
    $$

    a strictly monotone trajectory between two consecutive odd multiples of $\pi$.
4. If $E>2$, then $\theta$ is strictly monotone and $|\theta(s)-\theta(0)|\ge\sqrt{2(E-2)}\,|s|$ for all $s$, so $\theta$ is unbounded as $s\to\infty$ and as $s\to-\infty$.

## Depends on

- [Energy and global solutions of the pendulum equation](energy-and-global-solutions-of-the-pendulum-equation.md)
- [Period integral for the nonlinear pendulum](period-integral-for-the-nonlinear-pendulum.md)

## Proof depends on

- [Energy and global solutions of the pendulum equation](energy-and-global-solutions-of-the-pendulum-equation.md)
- [Oscillation period of a pendulum released from rest](oscillation-period-of-a-pendulum-released-from-rest.md), which defines the period as the time of the first return; the proof shows that the return exists
- [Period integral for the nonlinear pendulum](period-integral-for-the-nonlinear-pendulum.md), for the value of the period
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the displacement in item 4 and for the limits in item 2
- The derivative of the arctangent (`Real.hasDerivAt_arctan` in Mathlib), for the formula in item 3

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- G. B. Whitham, *Linear and Nonlinear Waves*, Wiley-Interscience, 1974, §17.10, pp. 606–607, for the oscillatory, kink and unbounded branches, as background.
- The statement in this form and its proof are derived here.
