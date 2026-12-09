# Scattered subword count

Number of occurrences of `u` as a scattered
subword of `w`: the number of index sequences `1 ≤ i₁ < ⋯ < iₖ ≤ n` with
`w_{iⱼ} = uⱼ` for all `j`, where `w = w₁ ⋯ wₙ` and `u = u₁ ⋯ uₖ`. By
convention the empty word has count `1` in every word. For example
`|aab|_{ab} = 2`.

## Sources

- S. Seki, "Absoluteness of subword inequality is undecidable", Theoretical Computer Science 418:116–120, 2012, doi:10.1016/j.tcs.2011.10.017, Section 1 (after Mateescu, Salomaa and Yu), with `|w|_λ = 1` as in arXiv:1108.2758v1.
