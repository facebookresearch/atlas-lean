# Explicit duration counter

For weights `q : ℕ → ℝ` on counter values and `d : ℕ`,
`explicitDurationProb q d` is the sum of `q c` over the counter values `c : ℕ` with `0 < c - t`
for every `t < d` and `c - d = 0`, in natural-number subtraction: a counter sampled as `c` on
entry and decremented at each position has the value `c - t` at position `t`, and the state is
held at the positions where it is positive.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
