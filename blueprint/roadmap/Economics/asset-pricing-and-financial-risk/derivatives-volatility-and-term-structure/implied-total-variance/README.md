# Implied total variance

With interest rates zero and the spot normalized to $1$, the normalized Black–Scholes call price is

$$
\mathrm{BS}(k, v) = \Phi\left(-\frac{k}{\sqrt v} + \frac{\sqrt v}{2}\right) - e^{k}\,\Phi\left(-\frac{k}{\sqrt v} - \frac{\sqrt v}{2}\right)
$$

for $v > 0$ and $\mathrm{BS}(k, 0) = (1 - e^{k})^{+}$, where $k$ is the log-moneyness and $v$ the total variance. For
each real $k$ the map $v \mapsto \mathrm{BS}(k, v)$ is a strictly increasing bijection of $[0, \infty)$ onto
$[(1 - e^{k})^{+}, 1)$, so a normalized call price $c$ with $(1 - e^{k})^{+} \le c < 1$ has exactly one implied total
variance $v \ge 0$ with $\mathrm{BS}(k, v) = c$; divided by the maturity it gives the squared implied volatility.

## Idea

Option prices are quoted through the one number that makes the Black–Scholes formula reproduce them. Working with the
total variance $v = \tau\Sigma^2$ instead of the volatility $\Sigma$ removes the maturity from the formula, so the
implied total variance is a function of log-moneyness and price alone. Asymptotic results about the volatility surface
(at long or short maturities, or in the wings) are statements about this inverse function.

## Statements

- [Implied total variance](implied-total-variance.md)

## Sources

- M. R. Tehranchi, "Asymptotics of implied volatility far from maturity", *Journal of Applied Probability* 46(3):629–650, 2009, <https://doi.org/10.1239/jap/1253279843>, Section 1 (the function BS, equation (1.1)) and Definition 2.1.
