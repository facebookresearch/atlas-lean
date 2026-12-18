# Strogatz two-coupled-oscillator theorem for human sleep-wake rhythms

In Strogatz's two-oscillator model of sleep and circadian rhythms, the phase difference locks stably when the frequency mismatch is below the total coupling, has a one-sided equilibrium at equality, and drifts in the direction of the mismatch beyond it.

Let $\theta_1,\theta_2$ be the phases of a circadian temperature oscillator and a sleep-wake oscillator with natural frequencies $\omega_1,\omega_2$ and coupling strengths $C_1,C_2>0$, obeying $\dot\theta_1=\omega_1+C_1\sin(\theta_2-\theta_1)$ and $\dot\theta_2=\omega_2+C_2\sin(\theta_1-\theta_2)$; let $\Delta\omega=\omega_1-\omega_2$ and $\phi=\theta_1-\theta_2$.

**Theorem (Strogatz, 1987).** Under the hypotheses above

$$
\dot\phi=\Delta\omega-(C_1+C_2)\sin\phi .
$$

If $|\Delta\omega|<C_1+C_2$, the equilibrium $\phi^*=\arcsin(\Delta\omega/(C_1+C_2))$ is hyperbolic and locally asymptotically stable, with common frequency $(C_2\omega_1+C_1\omega_2)/(C_1+C_2)$. If $|\Delta\omega|=C_1+C_2$, there is a single nonhyperbolic equilibrium modulo $2\pi$, attracting from one side only. If $|\Delta\omega|>C_1+C_2$, $\phi$ is strictly monotone with the sign of $\Delta\omega$ and $|\phi(t)|\to\infty$ (drift).

## Depends on

None.

## Proof depends on

- [Phase line of a scalar autonomous equation](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/invariant-regions-of-autonomous-systems/phase-line-of-a-scalar-autonomous-equation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two phase oscillators representing the circadian temperature pacemaker and the sleep-wake oscillator with sinusoidal mutual coupling
2. Scalar phase-difference equation and its equilibria
3. Strict locking, the nonhyperbolic boundary case and signed drift beyond the locking range

## Sources

- [S. H. Strogatz, *Human sleep and circadian rhythms: a simple model based on two coupled oscillators*, J. Math. Biol. 25 (1987), 327-347](https://doi.org/10.1007/BF00276440)
