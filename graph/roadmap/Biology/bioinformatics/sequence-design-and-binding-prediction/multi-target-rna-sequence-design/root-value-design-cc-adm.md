# The restricted precomputation computes `Z_π`

For local features, positive weights, a
2-colouring `side` that gives the two positions of every base pair different sides, and component
labels `comp` such that positions with the same label are joined by a path of base pairs, running
Algorithm 1 only on the cc-valid assignments of each bag of the elimination form of a tree
decomposition of `G_F` returns `Z_π`: valid designs are cc-valid on every bag
(`isCCValidOn_of_isValidDesign`), and other sequences have weight `0`.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section J.
