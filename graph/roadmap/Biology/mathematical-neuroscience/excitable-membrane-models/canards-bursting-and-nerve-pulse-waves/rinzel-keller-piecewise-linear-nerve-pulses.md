# Rinzel-Keller exact pulses and dispersion relation for piecewise-linear nerve equations

For the FitzHugh-Nagumo nerve equation with a piecewise-linear (Heaviside) nonlinearity, travelling waves can be computed in closed form: there are exactly two solitary pulses, fast and slow, and periodic wave trains with an explicit speed-wavelength dispersion relation.

Let $v_t = v_{xx} + H(v - a) - v - w$, $w_t = \varepsilon v$ on $x \in \mathbb{R}$, where $H$ is the Heaviside function, $0 < a < 1/2$ and $\varepsilon > 0$. A travelling wave is a solution $(v,w)(x + ct)$ with speed $c > 0$; a solitary pulse is one that tends to $(0,0)$ as $x + ct \to \pm \infty$ and exceeds $a$ on exactly one bounded interval.

**Theorem (Rinzel and Keller, 1973).** Under the hypotheses above, the solitary pulses are given explicitly by exponentials on the intervals where $v > a$ and $v < a$, and their speed $c$ and duration solve explicit transcendental matching equations; for $0 < \varepsilon < \varepsilon_{\max}(a)$ there are exactly two solitary pulses with speeds $0 < c_{\mathrm{slow}}(\varepsilon) < c_{\mathrm{fast}}(\varepsilon)$, the two branches meeting at $\varepsilon = \varepsilon_{\max}(a)$, and none for $\varepsilon > \varepsilon_{\max}(a)$; at $\varepsilon = 0$ the fast pulse reduces to the front of speed

$$
c_{\mathrm{fast}}(0) = \frac{1 - 2a}{\sqrt{a - a^2}} .
$$

Periodic wave trains of every sufficiently large period also exist, and their speed-period dispersion relation converges to the solitary-pulse speeds as the period tends to infinity.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Piecewise-linear travelling-wave ODE and matching across the two threshold crossings of a pulse.
2. Speed and duration equations of solitary pulses and the fold where the fast and slow branches meet.
3. Periodic wave trains and their dispersion relation with its long-wavelength limit.

## Sources

- [J. Rinzel and J. B. Keller, *Traveling wave solutions of a nerve conduction equation*, Biophys. J. 13 (1973), 1313-1337](<https://doi.org/10.1016/s0006-3495(73)86065-5>)
- [H. P. McKean, *Nagumo's equation*, Adv. Math. 4 (1970), 209-223](<https://doi.org/10.1016/0001-8708(70)90023-X>)
