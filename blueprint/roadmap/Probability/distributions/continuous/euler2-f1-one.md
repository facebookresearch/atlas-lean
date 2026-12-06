# Euler integral of `₂F₁(1, s; 1 + s; z)`

For real `s` and `z`,

$$\mathrm{euler2F1One}(s, z) = s \int_0^1 \frac{x^{s-1}}{1 - z x}\, dx.$$

For `s > 0` and `z < 1` the integral converges and this is the Gauss hypergeometric function
`₂F₁(1, s; 1 + s; z)` (Euler's integral representation, NIST DLMF 15.6.1 with `a = 1`, `b = s`,
`c = 1 + s`), its analytic continuation to `z ≤ -1` included. For `|z| < 1` it equals the series
`∑_n s / (s + n) z^n` (`ProbabilityTheory.hasSum_euler2F1One`), which is Mathlib's
`ordinaryHypergeometric 1 s (1 + s) z` (`ProbabilityTheory.euler2F1One_eq_ordinaryHypergeometric`).
The definition uses the interval integral over `(0, 1]` and Lean's conventions `x ^ (s - 1)` for
real powers and `a / 0 = 0`, and is evaluated for every real `s` and `z`.
