# Axonal conduction-delay phase shift in weakly coupled neural oscillators

A uniform axonal conduction delay in weak synaptic coupling shifts a non-constant averaged phase-interaction function rigidly by the delay time, causing in-phase synchrony to switch stability whenever the delay crosses a sign-changing zero of $H'$.

**Theorem.** Consider two identical weakly coupled neural oscillators with $T$-periodic limit cycle $x_0(t)$, coupling strength $0 < \varepsilon \ll 1$, and uniform axonal conduction delay $\tau \ge 0$ in the coupling:

$$
\dot{x}_1(t) = F(x_1(t)) + \varepsilon G\bigl(x_1(t),\, x_2(t - \tau)\bigr), \qquad \dot{x}_2(t) = F(x_2(t)) + \varepsilon G\bigl(x_2(t),\, x_1(t - \tau)\bigr).
$$

1. To leading order $O(\varepsilon)$ in weak-coupling averaging, $x_j(t - \tau) = x_0(\theta_j(t) - \tau) + O(\varepsilon)$, so the delayed averaged phase-interaction function is the exact phase-shifted function

    $$
    H_\tau(\phi) = H(\phi - \tau),
    $$

    where $H$ is the undelayed interaction function.

2. Consequently, the phase difference $\phi = \theta_2 - \theta_1$ obeys $\dot{\phi} = \varepsilon(H(-\phi - \tau) - H(\phi - \tau))$, in-phase synchrony ($\phi^* = 0$) remains an equilibrium for all $\tau \ge 0$, and its stability eigenvalue is

    $$
    \lambda_\tau(0) = -2\varepsilon\, H'(-\tau).
    $$

    Thus for non-constant $H$, in-phase synchrony is linearly stable if $H'(-\tau) > 0$ and unstable if $H'(-\tau) < 0$, switching stability whenever $-\tau$ crosses a zero of $H'$ where $H'$ changes sign.

**Derivation.** Along the unperturbed flow $\dot{\theta}_j = 1 + O(\varepsilon)$, $\theta_j(t - \tau) = \theta_j(t) - \tau + O(\varepsilon)$ for any fixed $\tau = O(1)$. Substituting into the definition of the averaged interaction integral replaces $x_0(t + \phi)$ by $x_0(t + \phi - \tau)$, giving $H_\tau(\phi) = H(\phi - \tau)$. Applying the two-oscillator stability criterion to $H_\tau$ yields $-2\varepsilon H_\tau'(0) = -2\varepsilon H'(-\tau)$.

## Depends on

- [Linear stability criterion for in-phase and anti-phase locking of two neural oscillators](two-neuron-phase-locking-stability-criterion.md)

## Proof depends on

- [Linear stability criterion for in-phase and anti-phase locking of two neural oscillators](two-neuron-phase-locking-stability-criterion.md)

## Sources

- S. M. Crook, G. B. Ermentrout, M. C. Vanier, and J. M. Bower, "The role of axonal delay in the synchronization of networks of coupled cortical oscillators," *Journal of Computational Neuroscience* 4(2) (1997), 161–172. <https://doi.org/10.1023/A:1008843412952>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 8. <https://doi.org/10.1007/978-0-387-87708-2>
