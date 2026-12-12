# Martingale measures with an integrable weight

Let $(\Omega, \mathcal F)$ be a measurable space with a filtration $(\mathcal F_t)_{t = 0, \dots, T}$ and an adapted $\mathbb R^d$-valued process $S$. Let $Q$ be a [probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) under which $S - S_0$ is a [local martingale](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md), let $\varphi \ge 1$ be a random variable, and let $f$ be a real random variable with $|f| \le \varphi$. Then there is a probability measure $Q'$ equivalent to $Q$ under which $S$ is a martingale, with $E_{Q'}[\varphi] < \infty$ and $E_{Q'}[f] \ge E_Q[f]$, where $E_Q[f] = E_Q[f^+] - E_Q[f^-]$ with $\infty - \infty = -\infty$.

## Depends on

- [Local, generalized and true martingales in discrete time](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md)
- [Probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [A probability with bounded density integrating countably many random variables](../one-period-nondominated-arbitrage-and-superhedging/bounded-density-integrating-countably-many-variables.md)
- [Superhedging bounds expectations under local martingale measures](../one-period-nondominated-arbitrage-and-superhedging/superhedging-bound-under-local-martingale-measures.md)

## Expansion

A proof reduces the claim to a classical superhedging duality under one reference measure with the weight $\varphi$, obtained from the Kreps–Yan separation argument in the weighted space of random variables $X$ with $E[|X/\varphi|] < \infty$ (Schachermayer (2004), Theorem 4.1). That weighted duality needs its own page, linked here. Until it is in place, this page is not ready.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Appendix, Lemma A.3 and its proof (PDF p. 36).
