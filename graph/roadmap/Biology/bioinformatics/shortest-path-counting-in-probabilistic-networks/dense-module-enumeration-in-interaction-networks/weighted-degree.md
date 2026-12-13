# Weighted degree in a module of an interaction network

For weights `W : V → V → ℝ` on the
nodes `V`, a module `U : Finset V` and a node `u`, `weightedDegree W U u = ∑_{v ∈ U \ {u}} W u v`,
the sum of the weights from `u` to the other nodes of `U`.

## Sources

- E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, "Enumeration of condition-dependent dense modules in protein interaction networks", Bioinformatics 25 (2009), 933–940, Definition 2, for `u ∈ U`.
