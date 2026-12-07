# State of the PC adjacency phase

The state and output of the adjacency phase: two tables, the estimated adjacency
$\mathrm{adj}(i, j)$, a Boolean for each ordered pair of nodes, and the recorded separating set
$\mathrm{sepset}(i, j)$, a set of nodes for each ordered pair. The structure imposes no condition
on them; the adjacency phase keeps both symmetric (for the separating sets, see
[Separating sets are stored symmetrically](pc-adjacency-sepset-symm.md)).
