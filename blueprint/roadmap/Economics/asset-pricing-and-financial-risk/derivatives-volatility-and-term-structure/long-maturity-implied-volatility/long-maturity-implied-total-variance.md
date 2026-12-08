# Long-maturity expansion of the implied total variance

Let $(S_t)_{t \ge 0}$ be a nonnegative continuous-time stochastic process with right-continuous paths, adapted to a
right-continuous filtration $(\mathcal F_t)_{t \ge 0}$, with $S_0 = 1$ and interest rate identically zero. Assume:

1. there is a locally equivalent probability measure $P$ under which $S$ is a [local martingale](../../../../Probability/martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md) and $P(S_t > 0) > 0$ for
   all $t \ge 0$ (expectations below are under $P$);
2. calls are priced by $C(t, T, K) = S_t - E[S_T \wedge K \mid \mathcal F_t]$, so that the time-$0$ normalized price of
   the call with log-moneyness $k$ and maturity $\tau$ is $1 - E[S_\tau \wedge e^{k}]$, which lies in
   $[(1 - e^{k})^{+}, 1)$;
3. $S_t \to 0$ almost surely as $t \to \infty$.

Let $V(k, \tau)$ be the [implied total variance](../implied-total-variance/implied-total-variance.md) of the price
$1 - E[S_\tau \wedge e^{k}]$ at log-moneyness $k$, and define $\varepsilon(k, \tau)$ by

$$
V(k, \tau) = -8\log E[S_\tau \wedge e^{k}] - 4\log\bigl[-\log E[S_\tau \wedge e^{k}]\bigr] + 4k - 4\log\pi + \varepsilon(k, \tau)
$$

whenever $0 < E[S_\tau \wedge e^{k}] < 1$. Then for every $\kappa > 0$ (the definition applies for all $|k| \le \kappa$ once
$\tau$ is large, since $E[S_\tau \wedge e^{\kappa}] \to 0$),

$$
\sup_{-\kappa \le k \le \kappa} |\varepsilon(k, \tau)| + \sup_{-\kappa \le k_1 < k_2 \le \kappa} \frac{|\varepsilon(k_2, \tau) - \varepsilon(k_1, \tau)|}{k_2 - k_1} \longrightarrow 0
\quad\text{as } \tau \to \infty .
$$

The implied volatility is $\Sigma(k, \tau) = \sqrt{V(k, \tau)/\tau}$.

## Depends on

- [Implied total variance](../implied-total-variance/implied-total-variance.md)
- [Local martingales and localization](../../../../Probability/martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Inverse Black–Scholes function near price one](inverse-black-scholes-near-price-one.md)
- [Bounded convergence theorem](../../../../MeasureTheory/integration/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)
- [Vega of a Black–Scholes call](../../part-01/black-scholes-delta-and-vega/has-deriv-at-black-scholes-call-sigma.md)

## Sources

- M. R. Tehranchi, "Asymptotics of implied volatility far from maturity", *Journal of Applied Probability* 46(3):629–650, 2009, <https://doi.org/10.1239/jap/1253279843>: Section 2 (the set-up, Assumption 2.1, the call prices $C(t, T, K) = S_t - E[S_T \wedge K \mid \mathcal F_t]$ with $(S_t - K)^{+} \le C(t, T, K) < S_t$, Definition 2.1 and Assumption 2.2) and Theorem 3.1 with its proof (the uniform limit of $\varepsilon$ from Lemma 3.2 by dominated convergence, and the difference quotients from one-sided derivatives in $k$).
