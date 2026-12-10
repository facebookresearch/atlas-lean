# A chain of self-looping states produces negative binomial segments

For `r ≥ 1`,
`p : ℝ` and `d : ℕ`, the duration weight of the chain states entered from `none` is
`entryDurationProb (selfLoopChain r p) (univ.erase none) none d = negBinomialTrialsPMF r p d`,
which is `C(d - 1, r - 1) p ^ r (1 - p) ^ (d - r)` for `d ≥ r` and `0` for `d < r`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
