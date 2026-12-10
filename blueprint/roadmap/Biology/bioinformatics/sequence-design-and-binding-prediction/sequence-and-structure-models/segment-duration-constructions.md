# Ladders and explicit counters versus chains of self-looping states

Let `D : ℕ` and let
`w : ℕ → ℝ` be a law on `{1, …, D}`: `0 ≤ w d` for every `d`, `w d = 0` unless `1 ≤ d ≤ D`, and
`∑_{k < D} w (k + 1) = 1`. Then the ladder `ladder D w` has stochastic transition weights and
its duration weights entered from `none` are `w`, and the explicit counter with law `w` has the
duration weights `w`. For `r ≥ 1` and `0 < p < 1`, the chain `selfLoopChain r p` has stochastic
transition weights, its duration weights entered from `none` are `negBinomialTrialsPMF r p`,
and they differ from every `w' : ℕ → ℝ` that vanishes beyond some `D' : ℕ`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
