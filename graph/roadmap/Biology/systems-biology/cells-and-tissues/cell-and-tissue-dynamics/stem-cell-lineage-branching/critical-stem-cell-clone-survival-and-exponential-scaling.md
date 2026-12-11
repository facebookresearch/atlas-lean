# Critical clone survival and exponential size scaling in homeostasis

For a homeostatic critical stem-cell branching process (symmetric-division probability $r > 0$) initiated from one labelled stem cell, the surviving clone size, rescaled by $r\lambda t$, converges in law to the unit exponential distribution.

**Setting.** Consider the critical stem-cell branching process with symmetric-division probability $r > 0$, division rate $\lambda > 0$ and $N(0) = 1$, the linear birth–death process with birth and death rates $b = d = r\lambda$. Its law at each time, its survival probability $1/(1 + r\lambda t)$ and its geometric conditional law are Kendall's, as on the linked pages.

**Theorem (Klein–Simons critical clone-size scaling).** As $t \to \infty$, the rescaled surviving clone size $N(t) / (r \lambda t)$ conditioned on $N(t) > 0$ converges in distribution to the unit exponential law $\mathrm{Exp}(1)$: $\mathbb{P}(N(t) / (r\lambda t) > x \mid N(t) > 0) \to e^{-x}$ for all $x \ge 0$. Moreover $\mathbb{E}[N(t) \mid N(t) > 0] = 1 + r \lambda t$ for every $t \ge 0$.

## Depends on

- [Symmetric and asymmetric stem-cell division branching model](stochastic-stem-cell-symmetric-asymmetric-division-model.md)
- [Kendall's law of the linear birth–death process](../../../../../Probability/branching-processes/linear-birth-death-process/prob.md)
- [Kendall's extinction probability for the birth–death process](../../../../../Probability/branching-processes/linear-birth-death-process/extinction-prob.md)
- [Kendall's geometric tail ratio](../../../../../Probability/branching-processes/linear-birth-death-process/geom-ratio.md)

## Proof depends on

- [Kendall's law of the linear birth–death process](../../../../../Probability/branching-processes/linear-birth-death-process/prob.md)
- [The generating function of Kendall's law](../../../../../Probability/branching-processes/linear-birth-death-process/has-sum-prob-mul-pow.md)
- [Mean population size of the linear birth–death process](../../../../../Probability/branching-processes/linear-birth-death-process/has-sum-mul-prob.md)

## Sources

- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Ch. III, §5 (critical continuous-time Markov branching processes). <https://doi.org/10.1007/978-3-642-65371-1>
- A. M. Klein and B. D. Simons, "Universal patterns of stem cell fate in cycling adult tissues", *Development* 138(15) (2011), 3103–3111, Box 2 (cell-autonomous self-renewal). <https://doi.org/10.1242/dev.060103>
