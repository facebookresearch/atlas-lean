# The standard normal distribution function near zero

Let $\Phi$ be the standard normal cumulative distribution function. Then, as $z \to 0$,

$$
\Phi(z) = \frac12 + \frac{1}{\sqrt{2\pi}}\Bigl(z - \frac{z^3}{6} + O(z^5)\Bigr).
$$

## Depends on

- [Has Deriv At std Normal cdf](../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/has-deriv-at-std-normal-cdf.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Cdf gaussian Real zero](../../../../Probability/distributions/continuous/continuity-of-the-gaussian-cdf/cdf-gaussian-real-zero.md)

By $\Phi(0) = \tfrac12$ and the integral of the derivative $\Phi' = \varphi$ (on $[0, z]$, or on $[z, 0]$ for $z < 0$), $\Phi(z) - \tfrac12 = (2\pi)^{-1/2}\int_0^z e^{-t^2/2}\,dt$.
For $u \ge 0$, $1 - u \le e^{-u} \le 1 - u + u^2/2$: the lower bound is $x + 1 \le e^x$ at $x = -u$ (Mathlib's `Real.add_one_le_exp`), and
$1 - u + u^2/2 - e^{-u}$ vanishes at $0$ and has derivative $e^{-u} - 1 + u \ge 0$ by the lower bound. With $u = t^2/2$, $e^{-t^2/2} = 1 - t^2/2 + \rho(t)$ with $0 \le \rho(t) \le t^4/8$,
and integrating over $[0, z]$ gives $\int_0^z e^{-t^2/2}\,dt = z - z^3/6 + \varepsilon(z)$ with $|\varepsilon(z)| \le |z|^5/40$, which gives the statement. The monotonicity of a function
with nonnegative derivative is not linked from this page.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Appendix 7.1, proof of Proposition 3.4 (the case $x = 0$), where the expansion is used as $z \to 0$. Read in the authors' accepted manuscript (King's College London repository).
