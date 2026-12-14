# Atmospheric methane mass budget and flow-pollutant concentration stabilization

In the one-box methane budget $\dot M=E-M/\tau$ with constant lifetime $\tau>0$, constant emissions $E>0$ drive the burden exponentially to the finite level $E\tau$, unlike a non-decaying stock gas, and ending emissions makes the burden decay with e-folding time $\tau$.

Let $M(t)\ge0$ be the atmospheric methane burden above a fixed natural background, in Tg (converted to a mole fraction by a fixed factor), and let $E(t)\ge0$ be the corresponding source in Tg per year, locally integrable on $[0,\infty)$. Assume a constant lifetime $\tau>0$: the sinks (oxidation by OH, soil uptake and stratospheric loss) remove methane in proportion to the burden, and chemical feedbacks on $\tau$ are neglected. The burden is the unique locally absolutely continuous function with given $M(0)$ satisfying $\dot M=E(t)-M/\tau$ for almost every $t\ge0$, namely

$$
M(t)=M(0)e^{-t/\tau}+\int_0^te^{-(t-s)/\tau}E(s)\,ds\qquad(t\ge0),
$$

which also covers sources that switch on or off abruptly.

**Theorem.** (1) If $E(t)=E>0$ is constant, then $M(t)=E\tau+(M(0)-E\tau)e^{-t/\tau}$, so $M$ converges monotonically to the unique steady state $M^{\ast}=E\tau$ with $|M(t)-M^{\ast}|=|M(0)-M^{\ast}|e^{-t/\tau}$. (2) If $E(t)=0$ for almost every $t\ge t_1$, then $M(t)=M(t_1)e^{-(t-t_1)/\tau}$ for $t\ge t_1$. (3) A non-decaying stock gas, an idealization with no removal, $G(t)=G(0)+\int_0^tE(s)\,ds$, grows without bound under the same constant emissions; so for warming proportional to burden with a positive coefficient, constant methane emissions give bounded methane warming while the stock gas gives ever-rising warming. Real $\mathrm{CO_2}$ is not such a stock gas: its impulse response decays partly, though not to zero. (4) Steady states respond linearly: changing constant emissions by $\delta E$ changes $M^{\ast}$ by $\tau\,\delta E$.

With a present-day total methane lifetime of about a decade, the burden approaches a new steady state within a few decades of a change in emissions.

## Depends on

- [Only external sources change the total stock](../../box-models-with-internal-transfers/has-deriv-at-total-stock.md)

## Proof depends on

- [Only external sources change the total stock](../../box-models-with-internal-transfers/has-deriv-at-total-stock.md)

## Expansion

The equation is linear with a constant coefficient; multiplying by $e^{t/\tau}$ shows that a locally absolutely continuous solution satisfies the integrated formula, and that the formula is locally absolutely continuous and satisfies the equation almost everywhere, so it is the unique solution. For constant $E$ the integral equals $E\tau(1-e^{-t/\tau})$, giving (1); restarting the formula at $t_1$ with zero source gives (2). Item (3) integrates the stock-gas balance, and item (4) differentiates $M^{\ast}=E\tau$.

## Sources

- M. Saunois, A. R. Stavert, B. Poulter, et al., The Global Methane Budget 2000–2017, Earth Syst. Sci. Data 12 (2020), 1561–1623, [DOI:10.5194/essd-12-1561-2020](https://doi.org/10.5194/essd-12-1561-2020)
- D. Archer, Global Warming: Understanding the Forecast, 2nd ed., Wiley (2011), Chapter 8
