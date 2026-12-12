# Lemma 3.5, exponential weak form

For `1 < p ≤ p'`,
`(p - 1) / p * exp (R p - R p') ≤ (p' - 1) / p'`. The order of the prices matters: at
`(p, p') = (3, 2)` the left side is `2187/4096` and the right side is `1/2`.

**Remarks.** The source's Lemma 3.5 assumes `p′ > p > 1` and states the strict inequality
`V(p) − V(p′) < ln(p/(p−1)) − ln(p′/(p′−1))`; its exponential form is then also strict. The proof
of Lemma 3.6 uses it as `e^{V(p)−V(p′)} < e^{ln(p/(p−1)) − ln(p′/(p′−1))}`. This version allows
`p = p'`, where both sides are equal, and states the weak inequality.

## Sources

- Alaei, Hartline, Niazadeh, Pountourakis and Yuan, arXiv:1507.02615v1, Lemma 3.5 (strict, for `p′ > p > 1`) and its use in the proof of Lemma 3.6.
