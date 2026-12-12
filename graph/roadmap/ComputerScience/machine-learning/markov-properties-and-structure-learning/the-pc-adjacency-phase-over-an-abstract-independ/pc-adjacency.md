# The population PC adjacency phase

Given a conditional-independence oracle on $n$ nodes,
this version starts with the complete graph and empty separating sets, applies one round at each
size $d=0,\ldots,n-1$ in order, and returns the final state.

## Sources

- M. Kalisch and P. Bühlmann, "Estimating high-dimensional directed acyclic graphs with the PC-algorithm", *Journal of Machine Learning Research* 8 (2007), §2.2.1, Algorithm 1, for the population adjacency algorithm. The fixed schedule of rounds is specific to this version.
