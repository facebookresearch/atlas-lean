# Stochastic transition weights

The transition weights `a` of an HMM `h` with finite state
set `S` and real weights are stochastic when `0 ≤ a(s, t)` for all states `s, t` and
`∑_t a(s, t) = 1` for every state `s`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213, Background, "Hidden Markov Models", Eq. (1).
