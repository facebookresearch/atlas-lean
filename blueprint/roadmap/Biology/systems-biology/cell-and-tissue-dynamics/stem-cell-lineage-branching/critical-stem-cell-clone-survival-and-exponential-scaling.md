# Critical clone survival and exponential size scaling in homeostasis

For a homeostatic critical stem-cell branching process ($r_+ = r_- = r > 0$) initiated from one labelled stem cell, the clone survival probability decays as $1 / (1 + r\lambda t)$, the mean surviving clone size grows linearly as $1 + r\lambda t$, and the conditional surviving size follows an exact geometric law converging to an exponential scaling distribution.

**Setting.** Consider the critical stem-cell branching process with $r_+ = r_- = r > 0$, division rate $\lambda > 0$, and $N(0) = 1$. Its probability generating function $G(s, t) = \mathbb{E}[s^{N(t)}]$ ($s \in [0, 1]$, $t \ge 0$) solves the backward Kolmogorov (Riccati) ODE

$$\partial_t G(s, t) = r \lambda\, \bigl(1 - G(s, t)\bigr)^2, \qquad G(s, 0) = s.$$

**Theorem (Klein–Simons critical clone-size scaling).** For every $t \ge 0$:

1. **Exact generating function:**

$$G(s, t) = 1 - \frac{1 - s}{1 + r \lambda t (1 - s)} = \frac{r \lambda t + (1 - r \lambda t) s}{1 + r \lambda t - r \lambda t\, s} \qquad (s \in [0, 1]).$$

2. **Algebraic survival decay and linear mean growth:**

$$\mathbb{P}(N(t) > 0) = \frac{1}{1 + r \lambda t}, \qquad \mathbb{E}[N(t) \mid N(t) > 0] = 1 + r \lambda t.$$

3. **Exact geometric conditional law and exponential scaling limit:** For every $n \ge 1$,

$$\mathbb{P}(N(t) = n \mid N(t) > 0) = \frac{1}{1 + r \lambda t} \left(\frac{r \lambda t}{1 + r \lambda t}\right)^{n - 1}.$$

Consequently, as $t \to \infty$, the rescaled surviving clone size $N(t) / (r \lambda t)$ conditioned on $N(t) > 0$ converges in distribution to the unit exponential law $\mathrm{Exp}(1)$: $\mathbb{P}(N(t) / (r\lambda t) > x \mid N(t) > 0) \to e^{-x}$ for all $x \ge 0$.

## Depends on

- [Symmetric and asymmetric stem-cell division branching model](stochastic-stem-cell-symmetric-asymmetric-division-model.md)

## Proof depends on

- [Symmetric and asymmetric stem-cell division branching model](stochastic-stem-cell-symmetric-asymmetric-division-model.md)

## Sources

- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Ch. III, §5 (critical continuous-time Markov branching processes). <https://doi.org/10.1007/978-3-642-65371-1>
- A. M. Klein and B. D. Simons, "Universal patterns of stem cell fate in cycling adult tissues", *Development* 138(15) (2011), 3103–3111, Box 1 and Fig. 2. <https://doi.org/10.1242/dev.060103>
