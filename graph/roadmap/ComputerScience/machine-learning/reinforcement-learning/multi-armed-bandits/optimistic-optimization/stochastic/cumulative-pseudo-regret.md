# Cumulative pseudo-regret

Consider the [interaction](strategies-and-interaction/interaction.md) over $n$ rounds of a strategy and a Markov kernel
$\nu$ from a nonempty measurable space $\mathcal X$ to $[0, 1]$, with mean-payoff function $f$ and best mean payoff
$f^* = \sup_{\mathcal X} f$. The *cumulative pseudo-regret* after $n$ rounds is the random variable

$$
R_n = n f^* - \sum_{t=1}^{n} f(X_t).
$$

## Remarks

*The sources.* Bubeck, Munos, Stoltz and Szepesvári first define the cumulative regret
$\widehat R_n = n f^* - \sum_{t=1}^n Y_t$ (p. 1659). Their cumulative pseudo-regret (Section 2, pp. 1659–1660) is
$R_n = n f^* - \sum_{t=1}^n f(X_t)$, in which the mean-payoffs of the arms played take the place of the rewards
actually received; since the tower rule gives
$\mathbb E[Y_t] = \mathbb E\big[\mathbb E[Y_t | X_t]\big] = \mathbb E[f(X_t)]$, the two quantities have equal
expectations, $\mathbb E[\widehat R_n] = \mathbb E[R_n]$. In their Remark 1 (p. 1660) the simple regret of a
recommendation $Z_n$ is $r_n = f^* - f(Z_n)$, and every result carries over to it once $Z_n = X_{T_n}$ is taken with
$T_n$ uniform on $\{1, \dots, n\}$, because then $\mathbb E[r_n] \le \mathbb E[R_n]/n$. Munos's monograph (Section
3.4.2, p. 53) returns the state $x(n) \stackrel{\text{def}}{=} x_T$ with $T \sim \mathcal U(\{1, 2, \dots, n\})$ (3.13),
and reads off at once that
$\mathbb E_T r_n = \mathbb E_T[f^* - f(x_T)] = \frac 1n \sum_{t=1}^n [f^* - f(x_t)] = \frac 1n R_n$ (3.14).

*The setting.* The statement above is the source's definition, for the interaction of a strategy with a Markov kernel,
the model of the source's arms on these pages. The cumulative pseudo-regret is a function of the history
$(X_1, Y_1, \dots, X_n, Y_n)$ of the interaction, and the strategy enters only through the law of that history. The
supremum $f^*$ is taken in the real numbers.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12
  (2011), 1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2 and Remark 1.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.2, equations (3.13) and (3.14).
