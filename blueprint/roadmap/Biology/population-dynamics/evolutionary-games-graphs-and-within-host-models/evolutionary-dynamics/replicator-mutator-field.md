# Replicator–mutator vector field

For a finite set of strategies `ι`, a fitness function
`f`, a real matrix `Q` and a population state `x : ι → ℝ`, the component
`∑ j, x j * f x j * Q j i - x i * f̄(x)` of the replicator–mutator equation
`ẋ_i = ∑_j x_j f_j(x) q_{ji} - x_i f̄(x)`, where `f̄(x) = ∑ j, x j * f x j`
(`MathlibExt.Biology.Dynamics.Replicator.meanFitness`) is the mean fitness when `x` is a frequency
vector. Chen et al. define it for frequencies `x i ∈ [0, 1]` with `∑ i, x i = 1`, and `Q j i` the
probability that an individual of strategy `j` changes to strategy `i`, with `∑ j, Q j i = 1` for
every `i`.

## Sources

- L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024), 114565 (preprint arXiv:2303.16558), Section 2.1 (the replicator–mutator equation).
