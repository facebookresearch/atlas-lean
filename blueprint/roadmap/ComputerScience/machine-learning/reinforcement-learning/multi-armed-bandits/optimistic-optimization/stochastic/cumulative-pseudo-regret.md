# Cumulative pseudo-regret

Consider the [interaction](strategies-and-interaction/interaction.md) over $n$ rounds of a strategy and a Markov kernel
$\nu$ from a nonempty measurable space $\mathcal X$ to $[0, 1]$, with mean-payoff function $f$ and best mean payoff
$f^* = \sup_{\mathcal X} f$. The *cumulative pseudo-regret* after $n$ rounds is the random variable

$$
R_n = n f^* - \sum_{t=1}^{n} f(X_t).
$$

## Remarks

*The sources.* Bubeck, Munos, Stoltz and Szepesvári define the cumulative regret,
"$\widehat R_n = n f^* - \sum_{t=1}^n Y_t$" (p. 1659), and then: "Finally, we define the cumulative pseudo-regret as
$R_n = n f^* - \sum_{t=1}^n f(X_t)$, that is, the actual rewards used in the definition of the regret are replaced by
the mean-payoffs of the arms pulled. Since (by the tower rule)
$\mathbb E[Y_t] = \mathbb E\big[\mathbb E[Y_t | X_t]\big] = \mathbb E[f(X_t)]$, the expected values
$\mathbb E[\widehat R_n]$ of the cumulative regret and $\mathbb E[R_n]$ of the cumulative pseudo-regret are the same"
(Section 2, pp. 1659–1660). Their Remark 1 defines the simple regret of a recommendation $Z_n$ as "$r_n = f^* - f(Z_n)$"
and adds: "all the results can be readily extended to the simple regret by considering the recommendation
$Z_n = X_{T_n}$, where $T_n$ is drawn uniformly at random in $\{1, \dots, n\}$. Indeed, in this case,
$\mathbb E[r_n] \le \mathbb E[R_n]/n$" (p. 1660). Munos's monograph takes the returned state
"$x(n) \stackrel{\text{def}}{=} x_T$, where $T \sim \mathcal U(\{1, 2, \dots, n\})$. (3.13)", and "Thus we immediately
deduce that $\mathbb E_T r_n = \mathbb E_T[f^* - f(x_T)] = \frac 1n \sum_{t=1}^n [f^* - f(x_t)] = \frac 1n R_n$. (3.14)"
(Section 3.4.2, p. 53).

*The setting.* The statement above is the source's definition, for the interaction of a strategy with a Markov kernel,
the model of the source's arms on these pages.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12
  (2011), 1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2 and Remark 1.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.2, equations (3.13) and (3.14).

## Depends on

- [Noisy evaluations](noisy-evaluations.md)
- [Mean-payoff function](mean-payoff-function.md)
- [Best mean payoff](best-mean-payoff.md)
- [The mean-payoff function is measurable with values in the unit interval](mean-payoff-function-is-measurable.md)
- [Interaction of a strategy with noisy evaluations](strategies-and-interaction/interaction.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
