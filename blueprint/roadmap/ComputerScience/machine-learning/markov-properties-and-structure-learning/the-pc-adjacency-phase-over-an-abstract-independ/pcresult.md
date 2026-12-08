# State of the PC adjacency phase

The state and output of the adjacency phase: two tables,
the estimated adjacency $\mathrm{adj}(i, j)$, a Boolean for each ordered pair of nodes, and the
recorded separating set $\mathrm{sepset}(i, j)$, a set of nodes for each ordered pair. The structure
imposes no condition on them. The adjacency phase stores its separating sets symmetrically
(`pcAdjacency_sepset_symm`).
