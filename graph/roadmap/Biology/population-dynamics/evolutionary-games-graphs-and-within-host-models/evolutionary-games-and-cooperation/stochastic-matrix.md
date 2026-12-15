# Stochastic matrix of the two-state stochastic game

For real vectors `q` on `Fin 6` and
`p`, `p'` on `Fin 8` with all entries in `[0, 1]` (hypotheses `hq`, `hp`, `hp'`),
`stochasticMatrix hq hp hp'` is the `StochasticMatrix 7`, on the eight outcomes `Fin (7 + 1)`,
whose entries are those of `transitionMatrix q p p'`, with the proofs of nonnegativity and of the
row sums from `transitionMatrix_mem_rowStochastic`.

## Sources

- M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications 14 (2023), 4153, Methods, Equations 6–9.
