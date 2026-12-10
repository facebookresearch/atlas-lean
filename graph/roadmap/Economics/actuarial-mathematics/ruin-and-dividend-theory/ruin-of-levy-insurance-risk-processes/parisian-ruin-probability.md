# Parisian ruin probability for a spectrally negative Lévy process

Let $X$ be a [spectrally negative Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md) with $E[X_1] > 0$ and [scale function](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md) $W = W^{(0)}$, extended by $W(x) = 0$ for $x < 0$, and let $r > 0$. For $t \ge 0$ let $g_t = \sup\{0 \le s \le t : X_s \ge 0\}$, with $\sup \emptyset = 0$, and let

$$\kappa_r = \inf\{t > r : t - g_t > r\}, \qquad \inf \emptyset = \infty,$$

the first time $X$ has stayed below $0$ for a consecutive period longer than $r$. Then for every $x \in \mathbb R$,

$$P_x(\kappa_r < \infty) = 1 - E[X_1]\, \frac{\int_0^\infty W(x + z)\, z\, P(X_r \in dz)}{\int_0^\infty z\, P(X_r \in dz)}.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md): $X$; $P_x$ is the law of $x + X$, as on the [Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/levy-process.md) page.
- [Scale functions of a spectrally negative Lévy process](../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W$.

## Proof depends on

No proof is written here yet.

## Sources

- R. Loeffen, I. Czarna and Z. Palmowski, "Parisian ruin probability for spectrally negative Lévy processes", *Bernoulli* 19(2):599–609, 2013, <https://doi.org/10.3150/11-BEJ404>, Section 1, the definition of $\kappa_r$ and Theorem 1, equation (2).
