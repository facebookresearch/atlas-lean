# Parent of a module in the dense-module search tree

For weights `W : V → V → ℝ` on the
linearly ordered nodes `V` and a nonempty module `U : Finset V`, `parent W U` is `U` with one node
deleted: the least node, in the order of `V`, among the nodes `u ∈ U` of minimum weighted degree
`weightedDegree W U u`. For `U = ∅` it is `∅`.

## Sources

- E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, Bioinformatics 25 (2009), 933–940, Section 2.1, the remark after Definition 3.
