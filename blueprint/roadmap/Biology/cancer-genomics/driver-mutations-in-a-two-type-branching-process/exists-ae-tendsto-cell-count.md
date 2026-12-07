# Almost sure limits of sequential mutant populations

For rates with `β_1 < α_1`, a number
`N` of tracked types and `ν_i > 0` for `1 ≤ i < N`, under the law `exactMeasure p N` conditioned
on `survivalSet p N` there are real random variables `V n` such that: for `1 ≤ n ≤ N`, almost
surely `0 < V n` and `Z_n(t) / (t^{r_n - 1} e^{δ_n t}) → V n` as `t → ∞`, with
`Z_n(t) = cellCount p N n ω t`; if `N ≥ 1`, then `V 1` is exponential of rate `λ_1 / α_1` (mean
`α_1 / λ_1`); and for `1 ≤ n < N`, almost surely `V (n + 1) = ν_n V n / (δ_n - λ_{n+1})` if
`λ_{n+1} < δ_n`, and `V (n + 1) = ν_n V n / r_n` if `λ_{n+1} = δ_n`.

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 1, Lemma 2 and Corollary 1; Results, Eqs. (1) and (3).
