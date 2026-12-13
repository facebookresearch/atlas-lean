# The logarithmic moments of the exponential distribution, up to order four

With `γ` the
Euler–Mascheroni constant and `ζ` the Riemann zeta function,

$$\int_0^\infty (\log t)^2 e^{-t}\,dt = \gamma^2 + \frac{\pi^2}{6}, \qquad
  \int_0^\infty (\log t)^3 e^{-t}\,dt = -\gamma^3 - \frac{\gamma\pi^2}{2} - 2\zeta(3),$$



$$\int_0^\infty (\log t)^4 e^{-t}\,dt = \gamma^4 + \gamma^2\pi^2 + 8\gamma\zeta(3) +
  \frac{3\pi^4}{20}.$$

Mathlib's `Real.eulerMascheroniConstant_eq_neg_integral_log` is the first moment, `-γ`.
