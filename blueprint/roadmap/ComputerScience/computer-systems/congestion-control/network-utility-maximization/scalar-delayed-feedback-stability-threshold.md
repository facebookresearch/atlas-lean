# Stability threshold of the scalar delayed feedback equation

The delayed feedback equation $\dot{y}(t) = -\alpha\, y(t - \tau)$ is asymptotically stable exactly when its gain–delay product is below $\pi/2$.

**Theorem.** Let $\alpha, \tau > 0$. Every root $s \in \mathbb{C}$ of the characteristic quasipolynomial $s + \alpha e^{-s\tau} = 0$ ($\alpha, \tau > 0$) has strictly negative real part ($\mathrm{Re}(s) < 0$) if and only if

$$
\alpha \tau < \frac{\pi}{2}.
$$

## Proof sketch

Substitute $s = i\omega$ ($\omega > 0$) into $s + \alpha e^{-s\tau} = 0$ to obtain $i\omega = -\alpha(\cos(\omega\tau) - i\sin(\omega\tau))$, which holds iff $\cos(\omega\tau) = 0$ and $\omega = \alpha \sin(\omega\tau)$; the smallest positive crossing occurs at $\omega\tau = \pi/2$ and $\alpha\tau = \pi/2$. For $\alpha\tau \in (0, \pi/2)$, continuity of roots from $\alpha \to 0^+$ (where the dominant root approaches $-\alpha < 0$) keeps all roots in the open left half-plane.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. D. Hayes, "Roots of the transcendental equation associated with a certain difference-differential equation", *Journal of the London Mathematical Society* 25 (1950), 226–232 (the stability region of $y'(t) = -a\, y(t - \tau)$).
