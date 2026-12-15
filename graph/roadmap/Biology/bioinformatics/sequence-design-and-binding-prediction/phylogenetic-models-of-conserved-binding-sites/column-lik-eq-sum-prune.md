# Column probability on a tree by pruning

For weights `w i` summing to `1`, the probability
of the bases `c` at the leaves of a tree `T` with branch lengths, under the mutation process of rate
`γ` at position `i` with the root base drawn from `w i` (Felsenstein's likelihood
`BranchLengthTree.columnLik`), is `∑ a, w i a * prune obs (pruningTree w i γ T) a` with the leaf
data `obs l = Pi.single (c l) 1`, the indicator vector of the base `c l` at leaf `l`: Felsenstein's
pruning recursion with the matrices `T_i` on the branches.

## Sources

- Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and Methods, "General phylogenies" (all unknown ancestors are summed over).
