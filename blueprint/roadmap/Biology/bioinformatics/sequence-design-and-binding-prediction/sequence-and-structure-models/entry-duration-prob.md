# Duration weight after an entry transition

For an HMM `h` with finite state set `S` and
real transition weights `a`, a finite set `A` of states, a state `e` and `d : ℕ`,
`entryDurationProb h A e d = ∑_{s ∈ A} a(e, s) · sojournProb h A s d`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
