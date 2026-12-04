# Normalization of the row-count likelihoods

**Normalization of the row-count likelihoods** (Szczurek and Beerenwinkel). For a pattern of
`n ≥ 1` genes and any parameters, `∑_{k=0}^{n} C(n, k) pₖ = 1`: each of the `C(n, k)` rows with
`k` ones has probability `pₖ`, and these probabilities add up to one. (For parameters in
`[0, 1]`, `pₖ ≥ 0` as well, `rowCountLikelihood_nonneg`.)

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, equations (1)–(2).
