# Scale parameters `ω_n`

`ω_1 = α_1 / λ_1` (and `ω_0 = ω_1` by convention), and for
`n ≥ 1`, with `λ = λ_{n+1}`, `δ = δ_n`, `r = r_n`: `ω_{n+1} = ν_n / (δ - λ) · ω_n` if `λ < δ`,
`ω_{n+1} = ν_n / r · ω_n` if `λ = δ`, and
`ω_{n+1} = (c_n ν_n (log ν_n⁻¹)^{r-1} ω_n)^{λ/δ}` if `δ < λ`, with `c_n = jumpScale p n`, the
natural power `r - 1` (truncated at `0`) and the real power `λ / δ`.

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, Eq. (2).
