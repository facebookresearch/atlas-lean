# Leading-order small-time implied volatility near the money

For the [leading-order small-time implied volatility](leading-order-small-time-implied-volatility-heston.md) $\sigma_0(x) = |x|/\sqrt{2\Lambda^*(x)}$ of the Heston model
and the Legendre transform $\Lambda^*$ of its [limiting cumulant generating function](heston-limiting-cumulant-generating-function.md), as $x \to 0$,

$$
\Lambda^*(x) = \frac{x^2}{2y_0} - \frac{\rho\sigma}{4y_0^2}\,x^3 + \frac{\sigma^2(19\rho^2 - 4)}{96y_0^3}\,x^4 + O(x^5),
\qquad
\sigma_0(x) = \sqrt{y_0}\Bigl(1 + \frac{\rho\sigma}{4y_0}\,x + \frac{1}{24}\Bigl(1 - \frac{5\rho^2}{2}\Bigr)\frac{\sigma^2}{y_0^2}\,x^2\Bigr) + O(x^3).
$$

In particular $\sigma_0$ extends continuously to $x = 0$ with $\sigma_0(0) = \sqrt{y_0}$.

## Depends on

- [Leading-order small-time implied volatility in the Heston model](leading-order-small-time-implied-volatility-heston.md)
- [Limiting cumulant generating function of the Heston model](heston-limiting-cumulant-generating-function.md)

## Proof depends on

- [The Heston limiting function on a vertical strip](heston-limiting-function-on-a-strip.md)
- [Maximizer in the Legendre transform of the Heston limiting function](maximizer-in-the-legendre-transform-of-the-heston-function.md)

The computation is written out here. With $u = \sigma\bar\rho p/2$ and $r = \rho/\bar\rho$,
$\bar\rho\cot u - \rho$ $= \bar\rho\bigl(u^{-1} - u/3 + O(u^3)\bigr) - \rho$, so $\Lambda(p)$ $= \frac{y_0p^2}{2}\bigl(1 - ru - u^2/3 + O(u^4)\bigr)^{-1}$ $= \frac{y_0p^2}{2}\bigl(1 + ru + (\tfrac13 + r^2)u^2 + O(u^3)\bigr)$,
that is, $\Lambda(p) = \frac{y_0}{2}p^2 + bp^3 + dp^4 + O(p^5)$ with $b = \frac{\rho\sigma y_0}{4}$ and $d = \frac{\sigma^2y_0(1 + 2\rho^2)}{24}$; $\Lambda$ is holomorphic near $0$ (strip lemma), so the
series may be differentiated. Since $\Lambda'(p^*(x)) = x$ with $p^*$ the maximizer, and $\Lambda'(p) = y_0p + O(p^2)$ is a local diffeomorphism at $0$ with
$p^*(0) = 0$, $p^*(x) \to 0$ as $x \to 0$, and inverting $\Lambda'(p) = y_0p + 3bp^2 + 4dp^3 + O(p^4)$ gives

$$
p^*(x) = \frac{x}{y_0} - \frac{3b}{y_0^3}x^2 + \bigl(\frac{18b^2}{y_0^5} - \frac{4d}{y_0^4}\bigr)x^3 + O(x^4).
$$

Substituting in $\Lambda^*(x) = p^*(x)x - \Lambda(p^*(x))$ gives

$$
\Lambda^*(x) = \frac{x^2}{2y_0} - \frac{b}{y_0^3}x^3 + \bigl(\frac{9b^2}{2y_0^5} - \frac{d}{y_0^4}\bigr)x^4 + O(x^5),
$$

which is the first display. Then $2\Lambda^*(x)/x^2 = y_0^{-1}(1 + \varepsilon)$ with

$$
\varepsilon = -\frac{2b}{y_0^2}x + \bigl(\frac{9b^2}{y_0^4} - \frac{2d}{y_0^3}\bigr)x^2 + O(x^3),
$$

and

$$
\sigma_0 = \sqrt{y_0}(1 + \varepsilon)^{-1/2} = \sqrt{y_0}\bigl(1 + \frac{b}{y_0^2}x + (\frac{d}{y_0^3} - \frac{3b^2}{y_0^4})x^2\bigr) + O(x^3),
$$

which
is the second display. The companion expansion of the first-order coefficient $a(x)$ is not stated here: $a$ involves the coefficient
of the Heston call-price expansion, whose complex logarithm has no branch fixed on these pages.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Corollary 4.3 (the expansion of $\sigma_0$) and Appendix 7.3, proof of Corollary 4.3 (the expansion of $\Lambda^*$, displayed there among the auxiliary quantities). Read in the authors' accepted manuscript (King's College London repository).
