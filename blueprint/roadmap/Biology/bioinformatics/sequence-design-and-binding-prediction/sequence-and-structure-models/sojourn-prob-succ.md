# First-step decomposition

For an HMM `h` with finite state set `S` and real transition
weights `a`, a finite set `A` of states, a state `s` and `d : ℕ`,
`sojournProb h A s (d + 1) = ∑_t a(s, t) · sojournProb h A t d` if `s ∈ A`, and
`sojournProb h A s (d + 1) = 0` if `s ∉ A`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
