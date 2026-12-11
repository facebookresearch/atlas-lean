# Choice probability at a node (Algorithm 2)

Stochastic backtracking visits the nodes from
the root down (by decreasing rank, so the separator of `x` is already assigned, by
`rank_lt_of_mem_sep`) and draws the value of the position `x` with probability proportional to its
term in the message of `x`: the value `S x` is drawn with probability
`gatedWeight x S * ∏_{c child of x} m_c(S) / m_x(S)`.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 2.
