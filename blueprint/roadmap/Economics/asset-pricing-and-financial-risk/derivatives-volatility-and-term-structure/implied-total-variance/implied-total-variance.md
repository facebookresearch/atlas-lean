# Implied total variance

Let $\Phi$ be the standard normal distribution function. Define $\mathrm{BS} : \mathbb{R} \times [0, \infty) \to [0, 1)$ by

$$
\mathrm{BS}(k, v) =
\begin{cases}
\Phi\left(-\dfrac{k}{\sqrt v} + \dfrac{\sqrt v}{2}\right) - e^{k}\,\Phi\left(-\dfrac{k}{\sqrt v} - \dfrac{\sqrt v}{2}\right), & v > 0,\\[1ex]
(1 - e^{k})^{+}, & v = 0.
\end{cases}
$$

For $v > 0$, $\mathrm{BS}(k, v)$ is the [Black–Scholes price of a European call](../../part-01/black-scholes-formula/black-scholes-call.md) with spot $1$,
strike $e^{k}$, interest rate $0$, volatility $\sqrt v$ and maturity $1$. For every real $k$, the map
$v \mapsto \mathrm{BS}(k, v)$ is strictly increasing from $[0, \infty)$ onto the interval $[(1 - e^{k})^{+}, 1)$.

**Definition.** For real $k$ and $c$ with $(1 - e^{k})^{+} \le c < 1$, the *implied total variance* of the normalized
call price $c$ at log-moneyness $k$ is the unique $v \ge 0$ with $\mathrm{BS}(k, v) = c$.

For a stock paying no dividends with current price $S > 0$, a European call with strike $K > 0$, time to maturity
$\tau > 0$ and price $C$, and a zero-coupon yield $r$ for that maturity, the implied volatility is the unique
$\Sigma \ge 0$ with $C/S = \mathrm{BS}(\log(K/S) - r\tau, \tau\Sigma^{2})$; it exists exactly when
$(S - Ke^{-r\tau})^{+} \le C < S$, and then $\tau\Sigma^{2}$ is the implied total variance of $C/S$ at log-moneyness
$\log(K/S) - r\tau$.

## Depends on

- [Black–Scholes price of a European call](../../part-01/black-scholes-formula/black-scholes-call.md)

## Proof depends on

- [The volatility derivative of the Black–Scholes call is S0 φ(d₁) √T](../../part-01/black-scholes-delta-and-vega/has-deriv-at-black-scholes-call-sigma.md)
- [Black–Scholes vega is positive](../../part-01/black-scholes-delta-and-vega/black-scholes-vega-pos.md)

With $\sigma = \sqrt v$, $S_0 = T = 1$, $r = 0$ and $K = e^{k}$, the two pages give $\frac{d}{dv}\mathrm{BS}(k, v) = \phi(d_1)/(2\sqrt v) > 0$ for $v > 0$, so $v \mapsto \mathrm{BS}(k, v)$ is continuous and strictly increasing on $(0, \infty)$. As $v \downarrow 0$, $-k/\sqrt v \pm \sqrt v/2 \to -\infty$ if $k > 0$ and $\to +\infty$ if $k < 0$, so $\mathrm{BS}(k, v) \to (1 - e^{k})^{+}$, and $\mathrm{BS}(0, v) = 2\Phi(\sqrt v/2) - 1 \to 0$; hence $\mathrm{BS}(k, \cdot)$ is continuous at $0$ and strictly increasing on $[0, \infty)$. As $v \to \infty$, $-k/\sqrt v + \sqrt v/2 \to +\infty$ and $-k/\sqrt v - \sqrt v/2 \to -\infty$, so $\mathrm{BS}(k, v) \to 1$. By the intermediate value theorem the image is $[(1 - e^{k})^{+}, 1)$.

## Sources

- M. R. Tehranchi, "Asymptotics of implied volatility far from maturity", *Journal of Applied Probability* 46(3):629–650, 2009, <https://doi.org/10.1239/jap/1253279843>, Section 1: equation (1.1), the definition of BS, and the statement that $v \mapsto \mathrm{BS}(k, v)$ is strictly increasing onto $[(1 - e^{k})^{+}, 1)$, so that the implied volatility exists exactly when $(S - Ke^{-r\tau})^{+} \le C < S$; Definition 2.1 (implied total variance and implied volatility).
