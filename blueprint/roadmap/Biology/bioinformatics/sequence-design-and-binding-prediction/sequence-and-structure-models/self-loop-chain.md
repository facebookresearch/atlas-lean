# Chain of self-looping states

For `r : ℕ` and `p : ℝ`, `selfLoopChain r p` is the HMM
with states `Option (Fin r)`, one observation, initial weight `1` at `none` and `0` elsewhere,
emission weights `1`, and transition weights `a(some k, some k) = 1 - p`,
`a(some (k + 1), some k) = p`, `a(some 0, none) = p`, `a(none, some k) = 1` if `k + 1 = r`,
`a(none, none) = 1` if `r = 0`, and `0` for every other pair. Naming convention: `none` is the
entry point, and `some k` is the chain state `k` steps before `some 0`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
