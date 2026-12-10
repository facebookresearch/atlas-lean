# The ladder realizes its skip weights

For `D : ℕ`, weights `w : ℕ → ℝ` and `d : ℕ`, the
duration weight of the ladder states entered from `none` is
`entryDurationProb (ladder D w) (univ.erase none) none d = w d` if `1 ≤ d ≤ D`, and `0`
otherwise.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
