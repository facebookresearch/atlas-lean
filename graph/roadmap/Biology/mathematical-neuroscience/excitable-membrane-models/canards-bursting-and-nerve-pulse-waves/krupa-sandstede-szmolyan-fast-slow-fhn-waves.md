# Krupa-Sandstede-Szmolyan fast and slow waves of FitzHugh-Nagumo

Geometric singular perturbation theory with blow-up proves that the FitzHugh-Nagumo equation has, besides the fast pulse, a slow travelling pulse with speed of order $\sqrt{\varepsilon}$, and that the fast and slow pulse branches are connected.

Let $u_t = u_{xx} + f(u) - w$, $w_t = \varepsilon(u - \gamma w)$ with $f(u) = u(1 - u)(u - a)$, $0 < a < 1/2$, $\gamma \ge 0$ small, and $0 < \varepsilon \ll 1$. Consider travelling waves $(u,w)(x + ct)$ homoclinic to the rest state $(0,0)$.

**Theorem (Krupa, Sandstede and Szmolyan, 1997).** Under the hypotheses above, for all sufficiently small $\varepsilon > 0$ there is a slow travelling pulse whose speed satisfies

$$
c_{\mathrm{slow}}(\varepsilon) = c_0 \sqrt{\varepsilon} + O(\varepsilon), \qquad c_0 > 0 ,
$$

obtained by blowing up the degenerate equilibrium of the travelling-wave system at $c = 0$, $\varepsilon = 0$; the branch of slow pulses continues to the branch of fast pulses with speed $c_{\mathrm{fast}}(\varepsilon) = c^* + O(\varepsilon)$, $c^* = \sqrt 2 (1/2 - a)$, so that the fast and slow pulses lie on a single curve of travelling pulses in the $(\varepsilon, c)$-plane, and the corresponding periodic wave trains exist as well.

## Depends on

None.

## Proof depends on

- [Existence of travelling pulses for the FitzHugh–Nagumo equations](../../fitzhugh-nagumo-model/travelling-pulses-in-nerve-models/existence-of-travelling-pulse-solutions-of-the-fitzhugh-nagumo-equatio.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Singular travelling-wave orbits of the fast and slow pulses.
2. Blow-up of the non-hyperbolic equilibrium governing slow pulses and the sqrt(epsilon) speed law.
3. Connection of the slow and fast pulse branches and construction of periodic wave trains.

## Sources

- [M. Krupa, B. Sandstede and P. Szmolyan, *Fast and slow waves in the FitzHugh-Nagumo equation*, J. Differential Equations 133 (1997), 49-97](https://doi.org/10.1006/jdeq.1996.3198)
