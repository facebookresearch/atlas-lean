# Infinite Littlestone trees

The class `H` admits an infinite Littlestone tree: the
depth-`⊤` case of `HasLittlestoneTree`. One labelling of the nodes of an infinite complete binary
tree, indexed by all finite binary words, realizes every finite binary path `y` by a concept
`h ∈ H`: at position `i`, `h` assigns the label `y[i]` to the node indexed by the preceding
prefix `y.take i`. The realizing concept may depend on the finite path; no concept realizing an
entire infinite branch is required. No finiteness or measurability assumptions are imposed.

## Sources

- O. Bousquet, S. Hanneke, S. Moran, R. van Handel, A. Yehudayoff, "A Theory of Universal Learning", STOC (2021), arXiv:2011.04483, Definition 1.7 and Section 1.4.
