# The data likelihood depends only on the row counts

**The data likelihood depends only on the row counts** (Szczurek and Beerenwinkel,
equation (2)). For a pattern of `n ≥ 1` genes and a data matrix `Y` with `N` independent rows,
the likelihood `∏ᵢ P(Y i | γ, δ, α, β)` equals `∏_{k=0}^{n} pₖ ^ cₖ`, where `cₖ` is the number of
rows with exactly `k` ones (`rowCounts`).

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, equation (2).
