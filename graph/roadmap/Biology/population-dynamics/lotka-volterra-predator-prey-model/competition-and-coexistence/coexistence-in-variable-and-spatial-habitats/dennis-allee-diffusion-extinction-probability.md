# Dennis's stochastic Allee-effect extinction probability theorem

For diffusion models of populations with an Allee effect, the probability of reaching a high level before extinction is a ratio of scale functions, and as noise vanishes it becomes a step at the critical density.

Let $dN_t = m(N_t)\,dt + \sqrt{\varepsilon v(N_t)}\,dW_t$ on $(0, K)$ with $\varepsilon > 0$, $m$ and $v$ continuous, $v > 0$ on $(0, K)$, and an Allee effect: $m < 0$ on $(0, C)$ and $m > 0$ on $(C, K)$ for a critical density $0 < C < K$. Let $s_\varepsilon(x) = \int_{x_0}^x \exp\bigl(-\int_{x_0}^y \tfrac{2m(z)}{\varepsilon v(z)}dz\bigr)dy$ be the scale function.

**Theorem (Dennis, 1989).** For $0 < a < x < b < K$, the probability of reaching $b$ before $a$ starting from $x$ is

$$
\mathbb{P}_x(\tau_b < \tau_a) = \frac{s_\varepsilon(x) - s_\varepsilon(a)}{s_\varepsilon(b) - s_\varepsilon(a)},
$$

and for fixed $a < C < b$, as $\varepsilon \to 0$ this probability tends to $1$ if $x > C$ and to $0$ if $x < C$. Thus the deterministic critical density becomes the point where the chance of extinction switches from near one to near zero, and noise makes extinction possible above it with probability decaying exponentially in $1/\varepsilon$.

## Depends on

None.

## Proof depends on

- [Itô's formula](../../../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-with-bounded-coeff.md)
- [Optional stopping theorem](../../../../../Probability/martingales/optional-stopping-theorem/integral-stopped-value-at-top-mono-of-un.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Diffusion models of populations with Allee effects.
2. Scale function and hitting probabilities for one-dimensional diffusions.
3. Small-noise asymptotics of the hitting probability and mean persistence times.

## Sources

- [B. Dennis, *Allee effects: population growth, critical density, and the chance of extinction*, Natural Resource Modeling 3 (1989), 481-538](https://doi.org/10.1111/j.1939-7445.1989.tb00119.x)
