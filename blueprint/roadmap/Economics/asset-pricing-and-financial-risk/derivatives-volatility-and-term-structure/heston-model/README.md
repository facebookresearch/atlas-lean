# Heston model

The Heston model describes a log-price $X$ with stochastic variance $Y$ following a square-root (Cox–Ingersoll–Ross)
diffusion: $dX_t = -\frac12Y_t\,dt + \sqrt{Y_t}\,dW_t$ and $dY_t = \kappa(\theta - Y_t)\,dt + \sigma\sqrt{Y_t}\,dZ_t$ with
$d\langle W, Z\rangle_t = \rho\,dt$, with $\kappa, \theta, \sigma > 0$, $|\rho| < 1$, $\kappa > \rho\sigma$, $Y_0 > 0$ and zero interest rates and dividends. The card also
defines the explicit function $\Lambda$ and its Legendre transform $\Lambda^*$, which Forde, Jacquier and Lee use as the limiting cumulant
generating function in their small-time analysis.

## Idea

The variance follows a mean-reverting square-root diffusion, and the correlation $\rho$ couples it to the log-price. The function
$\Lambda$ on this card is an explicit expression in the model parameters, defined on the interval $(p_-, p_+)$; Forde, Jacquier and Lee
use $\Lambda$ and $\Lambda^*$ in their small-maturity analysis of the model (see Sources).

## Statements

- [Heston model](heston-model.md)
- [Limiting cumulant generating function of the Heston model](heston-limiting-cumulant-generating-function.md)
- [Maximizer in the Legendre transform of the Heston limiting function](maximizer-in-the-legendre-transform-of-the-heston-function.md)
- [Leading-order small-time implied volatility in the Heston model](leading-order-small-time-implied-volatility-heston.md)
- [Leading-order small-time implied volatility near the money](leading-order-implied-volatility-near-the-money.md)
- [Small-maturity call prices in the Heston model](small-time-call-prices-in-the-heston-model.md)
- [The Heston limiting function on a vertical strip](heston-limiting-function-on-a-strip.md)
- [The real part of the Heston limiting function is largest on the real axis](real-part-of-the-heston-limiting-function-off-the-real-axis.md)
- [Saddlepoint of the exponent in the Heston call-price integral](saddlepoint-of-the-heston-exponent.md)
- [Black–Scholes call prices at small maturity](black-scholes-call-at-small-maturity.md)
- [Black–Scholes call prices at small maturity with constant volatility](black-scholes-call-at-small-maturity-constant-volatility.md)
- [Asymptotic expansion of the Gaussian tail](gaussian-tail-expansion-with-remainder.md)
- [The standard normal distribution function near zero](standard-normal-cdf-near-zero.md)

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Section 2.
