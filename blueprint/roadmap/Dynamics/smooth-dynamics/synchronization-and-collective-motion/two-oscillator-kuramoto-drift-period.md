# Exact drift period of two unlocked Kuramoto oscillators

For two coupled Kuramoto oscillators with $\Delta\omega = \omega_1 - \omega_2 > 0$ and subcritical coupling $0 \le K < \Delta\omega$, every trajectory of $\dot{\phi} = \Delta\omega - K\sin\phi$ drifts monotonically around $\mathbb{R}/2\pi\mathbb{Z}$ with exact return period $T(K, \Delta\omega) = \frac{2\pi}{\sqrt{(\Delta\omega)^2 - K^2}}$.

## Statement

Let $\Delta\omega = \omega_1 - \omega_2 > 0$ and $0 \le K < \Delta\omega$, and let $\phi : \mathbb{R} \to \mathbb{R}$ solve $\dot{\phi} = \Delta\omega - K\sin\phi$. Then $\dot{\phi}(t) \ge \Delta\omega - K > 0$ for all $t \in \mathbb{R}$, and the unique time $T > 0$ required for $\phi$ to advance by one full turn ($\phi(t + T) = \phi(t) + 2\pi$ for every $t \in \mathbb{R}$) is

$$
T(K, \Delta\omega) = \int_0^{2\pi} \frac{d\phi}{\Delta\omega - K\sin\phi} = \frac{2\pi}{\sqrt{(\Delta\omega)^2 - K^2}}.
$$

Consequently:

1. (**Uncoupled limit.**) At $K = 0$, $T(0, \Delta\omega) = 2\pi / \Delta\omega$.
2. (**Inverse-square-root critical slowing down.**) As $K \uparrow K_c = \Delta\omega$, the drift period diverges with exponent $-1/2$:

    $$
    T(K, \Delta\omega) = \frac{2\pi}{\sqrt{(\Delta\omega + K)(\Delta\omega - K)}} \sim \frac{\pi\sqrt{2}}{\sqrt{\Delta\omega\,(\Delta\omega - K)}} \qquad (K \uparrow \Delta\omega),
    $$

    reflecting the bottleneck near $\phi = \pi/2$ where the saddle-node equilibrium pair is about to form.

3. (**Average drift frequency.**) The long-time average frequency difference between the two oscillators equals $2\pi / T(K, \Delta\omega) = \sqrt{(\Delta\omega)^2 - K^2}$.

## Proof idea

Since $\Delta\omega - K\sin\phi \ge \Delta\omega - K > 0$ on $[-\pi, \pi]$, separating variables yields $T = \int_{-\pi}^{\pi} \frac{d\phi}{\Delta\omega - K\sin\phi}$. Apply the Weierstrass substitution $u = \tan(\phi / 2)$ ($u \in (-\infty, \infty)$), under which $\sin\phi = \frac{2u}{1 + u^2}$ and $d\phi = \frac{2\,du}{1 + u^2}$:

$$
T = \int_{-\infty}^{\infty} \frac{2\,du}{\Delta\omega(1 + u^2) - 2Ku} = \frac{2}{\Delta\omega} \int_{-\infty}^{\infty} \frac{du}{\bigl(u - K/\Delta\omega\bigr)^2 + \bigl((\Delta\omega)^2 - K^2\bigr) / (\Delta\omega)^2}.
$$

Setting $a = \sqrt{(\Delta\omega)^2 - K^2} / \Delta\omega > 0$ and using $\int_{-\infty}^\infty \frac{du}{(u - b)^2 + a^2} = \frac{\pi}{a}$ gives

$$
T = \frac{2}{\Delta\omega} \cdot \frac{\pi\,\Delta\omega}{\sqrt{(\Delta\omega)^2 - K^2}} = \frac{2\pi}{\sqrt{(\Delta\omega)^2 - K^2}}.
$$

## Depends on

- [Two-oscillator Kuramoto phase-difference reduction](two-oscillator-kuramoto-phase-difference-reduction.md)
- [Two-oscillator Kuramoto phase-locking bifurcation](two-oscillator-kuramoto-phase-locking-bifurcation.md)

## Proof depends on

- [Two-oscillator Kuramoto phase-difference reduction](two-oscillator-kuramoto-phase-difference-reduction.md)

## Sources

- S. H. Strogatz, [*Nonlinear Dynamics and Chaos*](https://doi.org/10.1201/9780429492563), 2nd ed., CRC Press, 2018, Section 4.3 (nonuniform oscillator period and square-root scaling law).
