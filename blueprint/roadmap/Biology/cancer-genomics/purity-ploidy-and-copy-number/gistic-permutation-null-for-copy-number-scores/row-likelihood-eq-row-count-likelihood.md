# Row likelihood depends only on the number of observed alterations

**Row likelihood depends only on the number of observed alterations** (Szczurek and
Beerenwinkel, equation (1)). For a pattern of `n ≥ 1` genes and any parameters `γ, δ, α, β`, the
probability of an observed row `y` with `k` ones, obtained by summing the complete-data
likelihood over the hidden coverage indicator, exclusive gene and true statuses, is
`pₖ = (1 - γ) αᵏ (1 - α)ⁿ⁻ᵏ + (γ / n) (k (1 - β) dᵏ⁻¹ (1 - d)ⁿ⁻ᵏ + (n - k) β dᵏ (1 - d)ⁿ⁻ᵏ⁻¹)`
with `d = δ (1 - β) + (1 - δ) α`.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, equation (1), and Text S1, equation (2).
