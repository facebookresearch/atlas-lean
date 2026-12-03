# Frobenius on Laurent series

Let `R` be a commutative ring of exponential characteristic
`p`. For a Laurent series `f ∈ R((t))`, the coefficient of `t^n` in `f^p` is
`frobenius (f.coeff (n / p))` when `p ∣ n`, and `0` otherwise: `f(t)^p = f^{(p)}(t^p)`, with
`f^{(p)}` obtained by raising each coefficient to the `p`-th power. Over `𝔽_p`, `f(t)^p = f(t^p)`.

This is the Laurent-series form of Mathlib's `PowerSeries.map_frobenius_expand`.
