# TIS accuracy score

For a profile `f` of P-sites relative to the start codon, the sum of `f`
over the in-frame positions of `[0, 14]` divided by its sum over the in-frame positions of
`[-15, 14]`. With Lean's `x / 0 = 0` the score is `0` when the second sum is `0`.

## Sources

- F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater and G. Viero, *riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS Computational Biology 14(8) (2018), e1006169, Results, Comparison with other tools (TIS accuracy score).
