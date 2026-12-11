# Superhedging bounds expectations under local martingale measures

Let $(\Omega, \mathcal F)$ be a measurable space with a [filtration](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal F_t)_{t = 0, \dots, T}$, let $S$ be an adapted $\mathbb R^d$-valued process, and let $f$ and $g = (g^1, \dots, g^e)$ be $\mathcal F$-measurable real random variables. Let $Q$ be a [probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) with $E_Q[g^i] = 0$ for all $i$ under which $S - S_0$ is a [local martingale](local-and-generalized-martingales-in-discrete-time.md). If $x \in \mathbb R$, $h \in \mathbb R^e$ and a predictable $\mathbb R^d$-valued process $H$ satisfy $x + H \bullet S_T + h g \ge f$ $Q$-a.s., then $E_Q[f] \le x$, where $E_Q[f] = E_Q[f^+] - E_Q[f^-]$ with $\infty - \infty = -\infty$.

## Depends on

- [Local, generalized and true martingales in discrete time](local-and-generalized-martingales-in-discrete-time.md)
- [Probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Local, generalized and true martingales in discrete time](local-and-generalized-martingales-in-discrete-time.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Appendix, Lemma A.2 and its proof (PDF pp. 35–36).
