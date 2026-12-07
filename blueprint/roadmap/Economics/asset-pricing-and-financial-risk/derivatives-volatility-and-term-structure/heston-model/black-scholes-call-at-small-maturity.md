# Black–Scholes call prices at small maturity

Let $\Sigma > 0$ and $c \in \mathbb{R}$, put $\sigma_t = \sqrt{\Sigma^2 + ct}$ for $t > 0$, with $t < \Sigma^2/|c|$ if $c < 0$, and let $C_{\mathrm{BS}}(x, t, \sigma_t)$ be the
[Black–Scholes price](../../part-01/black-scholes-formula/black-scholes-call.md) of a European call with spot $S_0 > 0$, strike $S_0e^x$, zero interest rate, volatility $\sigma_t$
and maturity $t$. Then, as $t \to 0$,

$$
\frac{C_{\mathrm{BS}}(x, t, \sigma_t)}{S_0} = (1 - e^x)^+ + \exp\Bigl(-\frac{x^2}{2\Sigma^2t} + \frac x2 + \frac{cx^2}{2\Sigma^4}\Bigr)\Bigl(\frac{\Sigma^3}{x^2\sqrt{2\pi}}\,t^{3/2} + O(t^{5/2})\Bigr)
\qquad\text{for } x \ne 0,
$$

$$
\frac{C_{\mathrm{BS}}(0, t, \sigma_t)}{S_0} = \frac{\Sigma}{\sqrt{2\pi}}\,t^{1/2} + \frac{1}{2\Sigma\sqrt{2\pi}}\Bigl(c - \frac{\Sigma^4}{12}\Bigr)t^{3/2} + O(t^{5/2}).
$$

## Depends on

- [Black–Scholes price of a European call](../../part-01/black-scholes-formula/black-scholes-call.md)

## Proof depends on

None yet linked: the proof uses the standard Gaussian tail expansion $1 - \Phi(z) = \varphi(z)(z^{-1} - z^{-3} + O(z^{-5}))$ as $z \to \infty$ and the Maclaurin expansion $\Phi(z) = \frac12 + (2\pi)^{-1/2}(z - z^3/6 + O(z^5))$ as $z \to 0$.

## Expansion

- Add settled-source planned pages for the Gaussian tail asymptotic expansion and the standard normal CDF expansion near zero, and link them under `## Proof depends on`.

With $d_\pm = (-x \pm \sigma_t^2t/2)/(\sigma_t\sqrt t)$, the price is $C_{\mathrm{BS}}/S_0 = N(d_+) - e^xN(d_-)$. For $x > 0$ both $d_\pm \to -\infty$, and the source inserts
the asymptotic series $1 - N(z) = (2\pi)^{-1/2}e^{-z^2/2}(z^{-1} - z^{-3} + O(z^{-5}))$ as $z \to \infty$, uses $-d_-^2/2 + x = -d_+^2/2$, and expands
$\exp(-d_+^2/2)$ and $d_-^{-1} - d_+^{-1} + d_+^{-3} - d_-^{-3}$ $= x^{-2}\Sigma^3t^{3/2} + O(t^{5/2})$. For $x < 0$,
$C_{\mathrm{BS}}/S_0 = (1 - e^x) - (1 - N(d_+)) + e^x(1 - N(d_-))$ with $d_\pm \to +\infty$, and the same series applied to $1 - N(d_\pm)$ gives the same
expansion of the second term, since $e^{-z^2/2}$ is even and $z^{-1} - z^{-3}$ is odd. For $x = 0$, $d_\pm = \pm\sigma_t\sqrt t/2 \to 0$, and $N(z) = \frac12 + (2\pi)^{-1/2}(z - z^3/6 + O(z^5))$
with $\sigma_t = \Sigma + ct/(2\Sigma) + O(t^2)$ gives the second formula.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Proposition 3.4 and its proof in Appendix 7.1. Read in the authors' accepted manuscript (King's College London repository). The $x = 0$ coefficient $\frac{1}{2\Sigma\sqrt{2\pi}}(c - \Sigma^4/12)$ corrects the misprinted $(c/\Sigma - \Sigma^4/12)$ in Proposition 3.4 of that manuscript (matching Corollary 3.5 when $c = 0$).
