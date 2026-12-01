# Implied volatility to arbitrary order

Along any path of log-strikes $k > 0$ and dimensionless implied volatilities $V$ for which the normalized call price
$C_-$ tends to $0$ with $\log(1/k)^{+} = o(L)$, where $L = \log(1/C_-)$, the implied volatility is determined by $L$ up to
$O(L^{-1/2})$: $V = G_-(k, L - \frac12\log L) + O(L^{-1/2})$, where $G_-(\kappa, u) = \sqrt2(\sqrt{u + \kappa} - \sqrt u)$.
A parallel statement holds when the covered-call price $C_+ = 1 - C_-$ tends to $0$.

## Idea

The implied volatility is the inverse of the Black–Scholes formula, and for small prices that formula is a Gaussian tail:
$C_-(\kappa, v) = \frac{1}{\sqrt{2\pi}}\int_0^v e^{-F(\kappa, w)}\,dw$ with $F(\kappa, v) = \kappa^2/(2v^2) - \kappa/2 + v^2/8$. So $L = \log(1/C_-)$ is
governed by $F(k, V)$, and inverting $F$ through the explicit functions $G_\pm$ turns information about $L$ into information about
$V$. Large strikes, short expiries and long expiries are all special paths of $(k, V)$.

## Statements

- [Implied volatility from small call prices](implied-volatility-from-small-call-prices.md)
- [Regimes of small option prices](regimes-of-small-option-prices.md)
- [Implied volatility from small covered-call prices](implied-volatility-from-small-covered-call-prices.md)

## Background

- [Implied total variance](../implied-total-variance/README.md)
- [Moment formula for implied volatility at extreme strikes](../moment-formula/README.md)

## Sources

- K. Gao and R. Lee, "Asymptotics of implied volatility to arbitrary order", *Finance and Stochastics* 18(2):349–392, 2014, <https://doi.org/10.1007/s00780-013-0223-6>, Sections 2–4 and 6.
