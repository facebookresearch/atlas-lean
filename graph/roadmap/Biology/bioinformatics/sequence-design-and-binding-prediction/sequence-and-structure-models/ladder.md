# Ladder of non-self-looping states

For `D : ℕ` and weights `w : ℕ → ℝ`, `ladder D w` is
the HMM with states `Option (Fin D)`, one observation, initial weight `1` at `none` and `0`
elsewhere, emission weights `1`, and transition weights `a(none, some k) = w (k + 1)`,
`a(none, none) = 1 - ∑_{k < D} w (k + 1)`, `a(some 0, none) = 1`,
`a(some (k + 1), some k) = 1`, and `0` for every other pair. Naming convention: `none` is the
entry point, and `some k` is the ladder state `k` steps before `some 0`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
