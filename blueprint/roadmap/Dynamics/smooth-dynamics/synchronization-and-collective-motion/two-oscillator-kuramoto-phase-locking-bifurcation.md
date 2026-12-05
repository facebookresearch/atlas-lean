# Two-oscillator Kuramoto phase-locking bifurcation

For two coupled Kuramoto oscillators with positive frequency detuning $\Delta\omega = \omega_1 - \omega_2 > 0$ and coupling $K \ge 0$, the phase-difference equation $\dot{\phi} = \Delta\omega - K\sin\phi$ on the circle $\mathbb{R}/2\pi\mathbb{Z}$ admits a phase-locked equilibrium if and only if $K \ge K_c = \Delta\omega$, born via a saddle-node bifurcation at $K = \Delta\omega$.

## Statement

Let $\Delta\omega = \omega_1 - \omega_2 > 0$ and $K \ge 0$, and consider the circle vector field $f(\phi, K) = \Delta\omega - K\sin\phi$ on $\mathbb{R}/2\pi\mathbb{Z}$.

1. (**Phase-locking threshold.**) A phase-locked equilibrium ($f(\phi^*, K) = 0$) exists if and only if $K \ge K_c = \Delta\omega$. For $0 \le K < \Delta\omega$, $f(\phi, K) \ge \Delta\omega - K > 0$ everywhere on $\mathbb{R}/2\pi\mathbb{Z}$, so no phase-locked state exists.
2. (**Hyperbolic pair above threshold.**) For every $K > \Delta\omega$, there are exactly two equilibria in $[0, 2\pi)$:

    $$
    \phi_-^*(K) = \arcsin\!\left(\frac{\Delta\omega}{K}\right) \in \left(0, \frac{\pi}{2}\right), \qquad \phi_+^*(K) = \pi - \arcsin\!\left(\frac{\Delta\omega}{K}\right) \in \left(\frac{\pi}{2}, \pi\right).
    $$

    Their derivatives satisfy

    $$
    f_\phi\bigl(\phi_-^*(K), K\bigr) = -\sqrt{K^2 - (\Delta\omega)^2} < 0, \qquad f_\phi\bigl(\phi_+^*(K), K\bigr) = +\sqrt{K^2 - (\Delta\omega)^2} > 0,
    $$

    so $\phi_-^*(K)$ is asymptotically stable (attracting all initial phases in $\mathbb{R}/2\pi\mathbb{Z} \setminus \{\phi_+^*(K)\}$) and $\phi_+^*(K)$ is unstable. At both equilibria, the two oscillators lock to the common frequency $\bar{\omega} = \frac{1}{2}(\omega_1 + \omega_2)$.

3. (**Saddle-node bifurcation at $K = K_c = \Delta\omega$.**) As $K \downarrow \Delta\omega$, $\phi_-^*(K)$ and $\phi_+^*(K)$ coalesce at $\phi^* = \pi/2$, where $f(\pi/2, \Delta\omega) = 0$, $f_\phi(\pi/2, \Delta\omega) = 0$, $f_{\phi\phi}(\pi/2, \Delta\omega) = \Delta\omega > 0$, and $f_K(\pi/2, \Delta\omega) = -1 \ne 0$, satisfying all nondegeneracy conditions of a saddle-node bifurcation on the circle.

## Hypothesis-removal check ($\Delta\omega = 0$)

Removing the strict detuning hypothesis $\Delta\omega > 0$ by setting $\Delta\omega = 0$ (identical natural frequencies $\omega_1 = \omega_2$) collapses the positive threshold to $K_c = 0$: the equation reduces to $\dot{\phi} = -K\sin\phi$, which for every $K > 0$ has the asymptotically stable in-phase equilibrium $\phi^* = 0$ ($f_\phi(0, K) = -K < 0$) and the unstable anti-phase equilibrium $\phi^* = \pi$ ($f_\phi(\pi, K) = K > 0$), with exact explicit solution $\tan(\phi(t)/2) = \tan(\phi(0)/2) e^{-Kt}$ for $\phi(0) \in (-\pi, \pi)$. At $K = 0$, every $\phi \in \mathbb{R}/2\pi\mathbb{Z}$ is neutrally fixed.

## Proof idea

Since $\sin\phi \in [-1, 1]$ and $\Delta\omega > 0$, solving $\sin\phi = \Delta\omega / K$ requires $K \ge \Delta\omega$. When $K > \Delta\omega$, $\Delta\omega / K \in (0, 1)$, so $\sin\phi = \Delta\omega / K$ has the unique solutions $\phi_-^* = \arcsin(\Delta\omega/K) \in (0, \pi/2)$ and $\phi_+^* = \pi - \phi_-^* \in (\pi/2, \pi)$ in $[0, 2\pi)$. Using $\cos(\phi_\pm^*) = \mp\sqrt{1 - (\Delta\omega/K)^2}$ gives

$$
f_\phi(\phi_\pm^*, K) = -K\cos(\phi_\pm^*) = \pm\sqrt{K^2 - (\Delta\omega)^2}.
$$

On the circle, $f(\phi, K) > 0$ on $(\phi_+^* - 2\pi, \phi_-^*)$ and $f(\phi, K) < 0$ on $(\phi_-^*, \phi_+^*)$, so monotone scalar flow criteria yield global convergence to $\phi_-^*$ from every $\phi(0) \not\equiv \phi_+^* \pmod{2\pi}$. At $K = \Delta\omega$, direct differentiation at $\phi = \pi/2$ verifies $f = f_\phi = 0$, $f_{\phi\phi} = \Delta\omega > 0$, and $f_K = -1 \ne 0$.

## Depends on

- [Two-oscillator Kuramoto phase-difference reduction](two-oscillator-kuramoto-phase-difference-reduction.md)
- [Lyapunov stability of an equilibrium of real solutions](../stability-of-equilibria/is-lyapunov-stable.md)

## Proof depends on

- [Two-oscillator Kuramoto phase-difference reduction](two-oscillator-kuramoto-phase-difference-reduction.md)
- [Stability from the sign of `F` on both sides of a zero](../stability-of-equilibria/is-lyapunov-stable-of-pos-of-neg.md)
- [Instability from the sign of `F` below a zero](../stability-of-equilibria/not-is-lyapunov-stable-of-neg.md)
- [Monotone convergence from below](../stability-of-equilibria/tendsto-of-forall-mem-ico-pos.md)
- [Monotone convergence from above](../stability-of-equilibria/tendsto-of-forall-mem-ioc-neg.md)

## Sources

- S. H. Strogatz, [*Nonlinear Dynamics and Chaos*](https://doi.org/10.1201/9780429492563), 2nd ed., CRC Press, 2018, Section 4.3 (nonuniform oscillator) and Section 8.6 (coupled oscillators).
