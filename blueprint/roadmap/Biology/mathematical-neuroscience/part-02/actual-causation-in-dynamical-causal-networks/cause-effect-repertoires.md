# Cause and effect repertoires under causal marginalization

The finite node state
spaces are nonempty (`hq`, `hr`). All parents belong to the past slice, and `hParents` says
that a node's interventional law depends only on those parents. At fixed background `U = u`,
the causal Markov condition and causal sufficiency are represented by the interventional
factorization `hFactorization`. `hTransition` restricts the observed states to a realization
of positive probability; occurrences are their restrictions to `X` and `Y`. The kernel is
nonnegative (`hNonneg`) and sums to one over each node's values (`hNormalized`).

The effect repertoire uniformly averages over the complement of `X` separately for every
future node, then multiplies. The cause repertoire uses a uniform-prior Bayes distribution
for each observed node, then normalizes their product. Its normalization is positive for
every observed occurrence. Empty conditioning gives the unconstrained repertoires, and the
empty target has probability one. Both information quantities are the stated base-two log
ratios and vanish under empty conditioning; for the observed occurrences they are positive
exactly when the constrained probability exceeds its unconstrained value.

## Sources

- L. Albantakis, W. Marshall, E. Hoel and G. Tononi, "What Caused What? A Quantitative Account of Actual Causation Using Dynamical Causal Networks", Entropy 21 (2019), 459, Sections 2.1–2.4, Eqs. 1–6, 11–12, https://doi.org/10.3390/e21050459.
