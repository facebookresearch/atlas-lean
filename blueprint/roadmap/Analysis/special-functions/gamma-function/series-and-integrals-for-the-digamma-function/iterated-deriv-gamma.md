# The derivatives of `Γ` as integrals

For every natural number `k` and every complex `s`
with `Re s > 0`,

$$\Gamma^{(k)}(s) = \int_0^\infty t^{s-1} (\log t)^k e^{-t}\,dt.$$

For `k = 1` this is Mathlib's `Complex.hasDerivAt_Gamma_of_re_pos`.
