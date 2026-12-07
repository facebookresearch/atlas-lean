# The capacity `Q`

`alaeiQ p = ∫_{(p, ∞)} alaeiDensity v dv`, a Bochner integral, for every
real `p`. For `p > 1` the density is integrable on `(p, ∞)` and this is the source's `Q`. For
`p ≤ 1` it is not integrable, and `alaeiQ p = 0` by the convention for non-integrable functions
(`alaeiQ_of_le_one`); the source's `Q(1) = ∞` is the limit `Q p → ∞` as `p → 1⁺`
(`tendsto_alaeiQ_nhdsGT_one`).

**Remarks.**

Source (arXiv:1507.02615v1, Theorem 1.1): "`Q(p) ≜ ∫_p^∞ −V′(v)/v dv`".

## Sources

- Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1, Theorem 1.1 (definition of `Q`) and proof of Lemma 3.7 (the boundary limit).
