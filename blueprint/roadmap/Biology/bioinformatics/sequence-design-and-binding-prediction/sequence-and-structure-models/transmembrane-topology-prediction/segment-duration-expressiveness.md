# Expressiveness of segment-duration models

Every probability law supported
within `{1, …, N}`, with `N ≥ 1`, is represented exactly by a ladder of `N`
non-self-looping states, whose entry may skip directly to any of them, and by a sampled,
decrementing duration counter. Zero weights are allowed. The entry law is a vector indexed by
`Fin N`: exactly `N` duration weights, with one normalization constraint. Counters can use any
positive-integer entry law, including a fixed duration, a finite window, or a geometric
duration. At segment boundaries the biological-state marginal is exactly the original
transition kernel `Q`; only the counter configuration is augmented, not the biological state
graph.

A chain of `r ≥ 1` self-looping states with common exit probability `0 < p < 1`
has negative-binomial duration mass `choose(d - 1, r - 1) * p^r * (1 - p)^(d - r)`
for `d ≥ r`, mean `r / p`, and a mode at least `r`. Its support is unbounded,
so it cannot equal any finite-window law. The case `r = 1` has geometric mass
`p * (1 - p)^(d - 1)` for `d ≥ 1`, mean `1 / p`, and mode `1`.

## Sources

- S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, "Transmembrane topology and signal peptide prediction using dynamic bayesian networks" (2008), Background, Duration modeling, https://doi.org/10.1371/journal.pcbi.1000213; L. R. Rabiner, "A tutorial on hidden Markov models and selected applications in speech recognition", Proceedings of the IEEE 77 (1989), 257–286, https://doi.org/10.1109/5.18626.
