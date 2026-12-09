# Two-oscillator Kuramoto phase-difference reduction

For two coupled Kuramoto oscillators with natural frequencies `$\omega_1, \omega_2$` and coupling `$K$`, the phase difference `$\phi = \theta_1 - \theta_2$` and mean phase `$\bar{\theta} = (\theta_1 + \theta_2)/2$` decouple exactly into `$\dot{\phi} = \Delta\omega - K\sin\phi$` and `$\dot{\bar{\theta}} = (\omega_1 + \omega_2)/2$`. Here the oscillators are indexed by `Fin 2`, so `$\omega_1 = \omega\,0$`, `$\omega_2 = \omega\,1$`, `$\phi(t) = \theta(t)\,0 - \theta(t)\,1$` and `$\bar{\theta}(t) = (\theta(t)\,0 + \theta(t)\,1)/2$` for a solution trajectory `$\theta$` of the two-oscillator field. The vector field is the all-to-all field with `$K/2$` per pair, and the identities hold for every real `$K$`.

## Statement

Let $\omega_1, \omega_2 \in \mathbb{R}$ and $K \ge 0$, and let $(\theta_1, \theta_2) : \mathbb{R} \to \mathbb{R}^2$ solve the $N = 2$ Kuramoto system

$$
\frac{d\theta_1}{dt} = \omega_1 + \frac{K}{2} \sin(\theta_2 - \theta_1), \qquad \frac{d\theta_2}{dt} = \omega_2 + \frac{K}{2} \sin(\theta_1 - \theta_2).
$$

Put $\Delta\omega = \omega_1 - \omega_2$, $\bar{\omega} = \frac{1}{2}(\omega_1 + \omega_2)$, $\phi(t) = \theta_1(t) - \theta_2(t)$, and $\bar{\theta}(t) = \frac{1}{2}(\theta_1(t) + \theta_2(t))$. Then $(\phi, \bar{\theta})$ solves the decoupled system

$$
\frac{d\phi}{dt} = \Delta\omega - K \sin\phi, \qquad \frac{d\bar{\theta}}{dt} = \bar{\omega}.
$$

In particular, the individual oscillator velocities at any phase-locked equilibrium $\phi^*$ ($\dot{\phi} = 0$) both equal $\bar{\omega} = \frac{1}{2}(\omega_1 + \omega_2)$.

## Proof idea

Subtracting the two ODEs and using $\sin(\theta_2 - \theta_1) = -\sin\phi$ gives

$$
\frac{d\phi}{dt} = (\omega_1 - \omega_2) + \frac{K}{2}\bigl(\sin(-\phi) - \sin\phi\bigr) = \Delta\omega - K\sin\phi.
$$

Adding the two ODEs and dividing by $2$ cancels the sine terms identically, giving $\dot{\bar{\theta}} = \bar{\omega}$. The coordinate change $(\theta_1, \theta_2) \mapsto (\phi, \bar{\theta})$ is an invertible linear isomorphism of $\mathbb{R}^2$ with inverse $\theta_1 = \bar{\theta} + \frac{1}{2}\phi$, $\theta_2 = \bar{\theta} - \frac{1}{2}\phi$, establishing equivalence in both directions: conversely, given any global solutions $\phi(t)$ and $\bar{\theta}(t) = \bar{\theta}(0) + \bar{\omega} t$ of the decoupled system, $\theta_1(t) = \bar{\theta}(t) + \frac{1}{2}\phi(t)$ and $\theta_2(t) = \bar{\theta}(t) - \frac{1}{2}\phi(t)$ solve the two-oscillator Kuramoto equations.

## Expansion

Statement prerequisites:

- [Finite-N Kuramoto oscillator model](finite-kuramoto-model.md)

Proof prerequisites:

- [Finite-N Kuramoto oscillator model](finite-kuramoto-model.md)

## Sources

- S. H. Strogatz, [*Nonlinear Dynamics and Chaos*](https://doi.org/10.1201/9780429492563), 2nd ed., CRC Press, 2018, Section 8.6 (coupled oscillators and phase locking).
- S. H. Strogatz, ["From Kuramoto to Crawford: exploring the onset of synchronization in populations of coupled oscillators"](https://doi.org/10.1016/S0167-2789(00)00094-4), *Physica D* 143 (2000), no. 1–4, 1–20, Section 2.
