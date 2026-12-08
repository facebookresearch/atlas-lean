# Small-maturity call prices in the Heston model

In the [Heston model](heston-model.md) with $S_t = e^{X_t}$ and $S_0 = e^{x_0}$, let $\Lambda$, $\Lambda^*$ and $p^*$ be as in the
[limiting cumulant generating function](heston-limiting-cumulant-generating-function.md) and its
[Legendre maximizer](maximizer-in-the-legendre-transform-of-the-heston-function.md). For $x \ne 0$, as $t \to 0$,

$$
\frac{E\bigl[(e^{X_t} - S_0e^x)^+\bigr]}{S_0} = (1 - e^x)^+ + \exp\Bigl(-\frac{\Lambda^*(x)}{t}\Bigr)\Bigl(\frac{A(x)}{\sqrt{2\pi}}\,t^{3/2} + O(t^{5/2})\Bigr),
\qquad A(x) = \frac{e^x\,U(p^*(x))}{p^*(x)^2\sqrt{\Lambda''(p^*(x))}},
$$

where, with $\bar\rho = \sqrt{1 - \rho^2}$, $d_0 = \sigma\bar\rho$, $d_1 = \frac{2\kappa\rho - \sigma}{2\bar\rho}\,i$, $g_0 = \frac{i\rho - \bar\rho}{i\rho + \bar\rho}$ and
$g_1$ $= \frac{2\kappa - \rho\sigma}{\sigma\bar\rho\,(i\rho + \bar\rho)^2}$, the source defines

$$
U(p) = \exp\Bigl(\frac{\kappa\theta}{\sigma^2}\Bigl((i\rho\sigma - d_0)\,ip - 2\log\frac{1 - g_0e^{-id_0p}}{1 - g_0}\Bigr)\Bigr)
\exp\Bigl(\frac{y_0e^{-id_0p}}{(1 - g_0e^{-id_0p})\sigma^2}\Bigl((i\rho\sigma - d_0)\,ipd_1 - (\kappa - d_1)(1 - e^{id_0p}) + \frac{(i\rho\sigma - d_0)(1 - e^{-id_0p})(g_1 - id_1g_0p)}{1 - g_0e^{-id_0p}}\Bigr)\Bigr).
$$

The statement is not yet precise: it needs a choice of branch of the complex logarithm in $U$. The source's Remarks 3.2 and 6.2 state that $U$ is
real on $(p_-, p_+)$, so that $A(x)$ is real; this also depends on the branch.

## Depends on

- [Heston model](heston-model.md)
- [Limiting cumulant generating function of the Heston model](heston-limiting-cumulant-generating-function.md)
- [Maximizer in the Legendre transform of the Heston limiting function](maximizer-in-the-legendre-transform-of-the-heston-function.md)

## Proof depends on

- [Saddlepoint of the exponent in the Heston call-price integral](saddlepoint-of-the-heston-exponent.md)
- [The real part of the Heston limiting function is largest on the real axis](real-part-of-the-heston-limiting-function-off-the-real-axis.md)

The source proves the expansion in its Section 6. It writes the call price as an inverse Fourier transform along a horizontal contour,
using Lee's Fourier inversion formula for calls (Lee, J. Comput. Finance 7 (2004), Theorem 5.1) and the martingale property of $e^X$
(Keller-Ressel, Math. Finance 21 (2011), Theorem 2.5); rescales the integrand; expands the rescaled characteristic function (its
Lemma 6.1); moves the contour through the saddlepoint $ip^*(x)$ (its Definition 6.6 and Lemma 6.7, after Bleistein and Handelsman, 1975),
with a technical estimate (its Lemma 6.4); and expands the integral (its Proposition 6.9). It uses facts from Forde and Jacquier
(Int. J. Theor. Appl. Finance 12 (2009)) about the explosion time of the moment generating function. These four works and the other Section 6 steps are not linked from
this page.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Theorem 3.1, (3.1), Remarks 3.2 and 3.3, and Section 6. Read in the authors' accepted manuscript (King's College London repository).
