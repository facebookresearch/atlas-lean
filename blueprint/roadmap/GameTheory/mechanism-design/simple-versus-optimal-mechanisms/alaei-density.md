# The density of the capacity `Q`

For every real `v`,
`alaeiDensity v = -RDeriv v / v = -(log (v² / (v² - 1)) - 2 / (v² - 1)) / v`, with the canonical
`RDeriv`. Here the logarithm of a nonzero real `x` is `log |x|`, `log 0 = 0` and `x / 0 = 0`; so
`alaeiDensity 0 = 0`, and for `0 < |v| < 1` the logarithm is taken of the negative number
`v² / (v² - 1)`. For `v > 1`, `RDeriv v` is the derivative of `R` at `v` (`hasDerivAt_R'`), this
is the source's `-V'(v)/v`, and it lies between `1/(v (v² - 1))` and `2/(v (v² - 1))`
(`alaeiDensity_ge`, `alaeiDensity_le`).

**Remarks.**

Source (arXiv:1507.02615v1, Theorem 1.1): the integrand `−V′(v)/v` of
"`Q(p) ≜ ∫_p^∞ −V′(v)/v dv`", for prices `v ≥ p > 1`.

## Sources

- Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1, Theorem 1.1, integrand of `Q` at prices `v > 1`.
