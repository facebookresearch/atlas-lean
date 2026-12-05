# Mutual exclusivity log-likelihood from row counts

For row counts `c` of a pattern of
`n` genes, `∑_{k=0}^{n} cₖ log pₖ`, with `pₖ = rowCountLikelihood γ δ α β n k`. Lean's
`Real.log 0 = 0` makes this the logarithm of `countLikelihood` only when that likelihood is
positive (`log_countLikelihood`); at a parameter of likelihood zero, the log-likelihood is `-∞`
by the usual convention.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, equation (2) and "Parameter estimation in the model without errors", equation (3).
