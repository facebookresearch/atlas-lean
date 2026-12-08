# Long-maturity implied volatility

Let a nonnegative continuous-time price process $S = (S_t)_{t \ge 0}$ with right-continuous paths adapted to a right-continuous filtration $(\mathcal F_t)_{t \ge 0}$, $S_0 = 1$ and zero interest rate, be a local martingale under a locally equivalent measure $P$,
with $P(S_t > 0) > 0$ for all $t$ and $S_t \to 0$ almost surely, and price calls by
$C(0, \tau, e^{k}) = 1 - E[S_\tau \wedge e^{k}]$. Then the implied total variance satisfies

$$
V(k, \tau) = -8\log E[S_\tau\wedge e^{k}] - 4\log\bigl(-\log E[S_\tau\wedge e^{k}]\bigr) + 4k - 4\log\pi + \varepsilon(k,\tau),
$$

where $\varepsilon(\cdot, \tau)$ and its difference quotients tend to $0$ uniformly on compact sets of log-moneyness as
$\tau \to \infty$.

## Idea

Far from maturity the normalized call price $1 - E[S_\tau \wedge e^{k}]$ tends to $1$, and the Black–Scholes inverse
near price $1$ has an explicit expansion obtained from Mills' ratio. Composing the two gives the total variance in terms
of the single quantity $E[S_\tau \wedge e^{k}]$, with an error that vanishes uniformly together with its slope in $k$.
The leading term $-8\log E[S_\tau\wedge e^{k}]$ relates the long-dated smile to the decay of $E[S_\tau\wedge e^{k}]$.

## Statements

- [Long-maturity expansion of the implied total variance](long-maturity-implied-total-variance.md)
- [Inverse Black–Scholes function near price one](inverse-black-scholes-near-price-one.md): the deterministic expansion used in the proof

## Background

- [Implied total variance](../implied-total-variance/README.md)

## Sources

- M. R. Tehranchi, "Asymptotics of implied volatility far from maturity", *Journal of Applied Probability* 46(3):629–650, 2009, <https://doi.org/10.1239/jap/1253279843>, Section 2 (Assumptions 2.1 and 2.2, Definition 2.1), Section 3 (Theorem 3.1, Lemmas 3.1 and 3.2).
