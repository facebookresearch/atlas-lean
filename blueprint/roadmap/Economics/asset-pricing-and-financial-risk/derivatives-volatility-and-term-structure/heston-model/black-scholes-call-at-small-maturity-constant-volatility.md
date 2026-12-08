# Black–Scholes call prices at small maturity with constant volatility

Let $\Sigma > 0$ and let $C_{\mathrm{BS}}(x, t, \Sigma)$ be the [Black–Scholes price](../../part-01/black-scholes-formula/black-scholes-call.md) of a European call with spot $S_0 > 0$,
strike $S_0e^x$, zero interest rate, volatility $\Sigma$ and maturity $t$. For $x \ne 0$ put $A_{\mathrm{BS}}(x, \Sigma) = \frac{\Sigma^3}{x^2}e^{x/2}$. Then, as $t \to 0$,

$$
\frac{C_{\mathrm{BS}}(x, t, \Sigma)}{S_0} = (1 - e^x)^+ + \exp\Bigl(-\frac{x^2}{2\Sigma^2t}\Bigr)\Bigl(\frac{A_{\mathrm{BS}}(x, \Sigma)}{\sqrt{2\pi}}\,t^{3/2} + O(t^{5/2})\Bigr)\qquad\text{for } x \ne 0,
$$

$$
\frac{C_{\mathrm{BS}}(0, t, \Sigma)}{S_0} = \frac{\Sigma}{\sqrt{2\pi}}\,t^{1/2} - \frac{\Sigma^3}{24\sqrt{2\pi}}\,t^{3/2} + O(t^{5/2}).
$$

## Depends on

- [Black–Scholes price of a European call](../../part-01/black-scholes-formula/black-scholes-call.md)

## Proof depends on

- [Black–Scholes call prices at small maturity](black-scholes-call-at-small-maturity.md)

This is the case $c = 0$, where $\sigma_t = \Sigma$ for all $t > 0$.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Corollary 3.5 and (3.2). Read in the authors' accepted manuscript (King's College London repository).
