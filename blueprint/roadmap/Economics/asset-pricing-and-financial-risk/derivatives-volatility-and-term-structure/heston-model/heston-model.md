# Heston model

On a filtered probability space satisfying the usual conditions and supporting two standard Brownian motions $W$ and $Z$
with $d\langle W, Z\rangle_t = \rho\,dt$, the *Heston model* for the logarithm $X_t = \log S_t$ of a stock price, with
zero interest rates and dividends, is the system

$$
dX_t = -\tfrac12 Y_t\,dt + \sqrt{Y_t}\,dW_t,\quad X_0 = x_0 \in \mathbb{R},
\qquad
dY_t = \kappa(\theta - Y_t)\,dt + \sigma\sqrt{Y_t}\,dZ_t,\quad Y_0 = y_0 > 0,
$$

with parameters $\kappa > 0$, $\theta > 0$, $\sigma > 0$ and $|\rho| < 1$, together with the assumption $\kappa > \rho\sigma$.
A Heston model with these parameters consists of a continuous adapted process $Y \ge 0$ satisfying the variance equation almost surely for every $t$, with the integral against $Z$ a stochastic integral against a continuous local martingale, together with $X$ defined by the first equation. This page asserts no existence: the source discusses existence, uniqueness and nonnegativity of solutions of the variance equation, and this page states no such result. Write $S_0 = e^{x_0}$ and $\bar\rho = \sqrt{1 - \rho^2}$.

## Depends on

- [Existence of Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Stochastic integral against a continuous local martingale](../../../../Probability/stochastic-calculus/it-integral/stochastic-integral-against-continuous-local-mar.md)
- [Quadratic variation of continuous local martingales](../../../../Probability/martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Section 2, system (2.1) with the parameter conditions and the standing assumption $\kappa > \rho\sigma$.
