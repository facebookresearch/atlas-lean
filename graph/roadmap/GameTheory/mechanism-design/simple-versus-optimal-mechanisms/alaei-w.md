# The function `W` of Lemma 3.6

For all real `p, x`,
`alaeiW p x = R p - alaeiQ p - R x + alaeiQ x - (p - 1)/p · (exp (R p - R x) - 1)`, with the
canonical `R` (the source's `V`), the capacity `alaeiQ` and these conventions: the logarithm in `R`
of a nonzero real `y` is `log |y|`, `log 0 = 0`, and `x / 0 = 0`, so at `p = 0` the coefficient
`(p - 1)/p` is `0`. Lemma 3.6 of the source assumes `p′ > p > 1`, and its proof uses the
diagonal value `W(p, p) = 0` as the starting point. `alaeiW` vanishes on the diagonal `x = p`
(by the formula), and `alaeiW_nonneg` shows `alaeiW p x ≥ 0` for `x ≥ p > 1`. For an arbitrary
real pair the formula need not be nonnegative.

**Remarks.** The proof of Lemma 3.6 defines
`W(p,p′) ≜ V(p) − Q(p) − V(p′) + Q(p′) + q − pq`,
with `q = (exp(V(p) − V(p′)) − 1)/p` and `p′ > p > 1`. Here `x` plays the role of `p′`.

## Sources

- Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1, proof of Lemma 3.6 (definition of `W` and its diagonal value).
