# Search

Search the perturbations of at most `k` fixed genes in increasing size for successor
lists `L`, initial states `A`, phenotype `B`, and `goal`, using one super-source/super-sink
BFS per tested candidate. Return the first candidate whose target is unreachable, or
`none` if all candidates reach the target, together with the tested prefix and charge.
Each test contributes its BFS charge plus `graphSize L + n + 1`; enumeration adds
`(n + 1)^3 * (number of candidates + 1)` even if the search stops early.
Costs use an explicit graph with indexed states and constant-time visited/target arrays.
