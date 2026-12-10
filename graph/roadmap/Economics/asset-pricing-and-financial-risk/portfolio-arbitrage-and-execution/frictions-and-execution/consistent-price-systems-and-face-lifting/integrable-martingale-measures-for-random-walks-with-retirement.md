# Martingale measures with integrable running maximum for a random walk with retirement

Let $(X_n)_{n \ge 0}$ be a [random walk with retirement](random-walk-with-retirement.md) on $(\Omega, \mathcal G, (\mathcal G_n), P)$ and let $f : (0, \infty) \to \mathbb R$ be any function. Then there is a predictable process $(\alpha_n)_{n \ge 1}$ with values in $[1/2, 1)$, so that $\prod_{i \le n}(1 - \alpha_i) \le 2^{-n}$ and part 2 of [the martingale-measure lemma](martingale-measures-for-random-walks-with-retirement.md) applies, whose corresponding measure $Q^\alpha$ from part 1 has the same null sets as $P$ and satisfies

$$E_{Q^\alpha}\Bigl[\sup_{n \ge 0} f(X_n)\Bigr] < \infty.$$

In particular, for $f(x) = x$, $X$ is a uniformly integrable $Q^\alpha$-martingale.

## Depends on

- [Random walk with retirement](random-walk-with-retirement.md)
- [Martingale measures for a random walk with retirement](martingale-measures-for-random-walks-with-retirement.md)

## Proof depends on

- [Martingale measures for a random walk with retirement](martingale-measures-for-random-walks-with-retirement.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Lemma 2.6 and its proof (summation by parts, $E[M] = s_0 + \sum_{m \ge 1} (s_m - s_{m-1})\, Q(M \ge s_m)$ for the running maximum $M$ of the symmetrized nondecreasing values $s_m$, which is monotone convergence applied to $M - s_0 = \sum_{m \ge 1} (s_m - s_{m-1}) 1_{\{M \ge s_m\}}$; then bounds on $Q(M \ge s_m)$ over the stopping times $\tau_m = \min\{n : |\sum_{i \le n} R_i| \ge m\}$, choosing the value of $\alpha$ at the step after $\tau_{m-1}$ close to 1 and $\alpha = 1/2$ at all other steps). The source's proof only needs the numbers $\delta_m = 1 - \alpha$ at those steps to be small enough; taking each $\delta_m \le 1/2$ gives $1 - \alpha_n \le 1/2$ for every $n$, which is the uniform bound stated here. The statement about uniform integrability is the remark before Lemma 2.6.
