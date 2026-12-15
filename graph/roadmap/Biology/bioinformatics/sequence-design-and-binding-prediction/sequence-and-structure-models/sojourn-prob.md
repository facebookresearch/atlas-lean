# Sojourn weight of a segment

For an HMM `h` with finite state set `S` and real transition
weights `a`, a finite set `A` of states, a state `s` and `d : ℕ`, `sojournProb h A s d` is the
sum of `a(z 0, z 1) a(z 1, z 2) ⋯ a(z (d - 1), z d)` over the state paths
`z = (z 0, …, z d) ∈ S ^ (d + 1)` with `z 0 = s`, `z i ∈ A` for `i < d` and `z d ∉ A`. At `d = 0`
the empty product is `1`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Duration modeling".
