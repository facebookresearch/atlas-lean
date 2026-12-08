# The population PC adjacency phase

This deterministic version of the population PC adjacency
phase starts with the complete graph on n nodes and empty separating sets. For the given
conditional-independence oracle, it applies one round at each size d = 0, …, n−1, in order, and
returns the final state.

## Sources

- M. Kalisch and P. Bühlmann, "Estimating high-dimensional directed acyclic graphs with the PC-algorithm", *Journal of Machine Learning Research* 8 (2007), Algorithm 1, for the underlying algorithm; the fixed schedule of rounds is this version's.
