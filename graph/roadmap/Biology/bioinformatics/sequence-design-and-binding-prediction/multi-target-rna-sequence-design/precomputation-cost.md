# Cost of the precomputation (Algorithm 1)

Each table entry at a node `x` combines the
`|φ(x)|` functions assigned to `x` and the messages of the children of `x`, at one unit per function
combined; the root combines its functions and the messages of its children once. The cost is the
total number of functions combined. Additions, the admissibility tests and the bookkeeping are free.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section I, Proposition 3 and its proof.
