# The derivative of `W` in its second price

For `x > 1` and every real `p`, `alaeiW p` has
derivative `-RDeriv x * ((x - 1)/x - (p - 1)/p * exp (R p - R x))` at `x`. Division by zero is
zero; in particular the exponential term has coefficient zero at `p = 0`, where the derivative is
`-RDeriv x * (x - 1)/x` (at `x = 2`, `-RDeriv 2 / 2`).

**Remarks.** The proof of Lemma 3.6 computes this derivative for `p′ > p > 1` (there `x = p′`)
and uses it to show that `W(p, ·)` increases. Here the first price `p` is any real number; only
`x > 1` is needed, where `R` and `alaeiQ` are differentiable.

## Sources

- Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1, proof of Lemma 3.6 (the derivative `∂W/∂p′`, for `p′ > p > 1`).
