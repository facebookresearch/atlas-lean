# Infinite Littlestone trees

The class `H` admits an infinite Littlestone tree: the
depth-`⊤` case of `HasLittlestoneTree`. One labelling of the nodes of an infinite complete binary
tree, indexed by all finite binary words, realizes every finite binary path `y` by a concept
`h ∈ H`: at position `i`, `h` assigns the label `y[i]` to the node indexed by the preceding
prefix `y.take i`. The realizing concept may depend on the finite path; no concept realizing an
entire infinite branch is required. No finiteness or measurability assumptions are imposed.

## Remarks

The source's claims beyond the statement above.

“The Littlestone dimension is the supremum of the depths of finite Littlestone trees; an infinite Littlestone tree forces infinite Littlestone dimension, but the converse fails in general (a class may have Littlestone trees of every finite depth and no infinite one).” — ATLAS, “Infinite Littlestone trees”, `ecdb4691`, line 9, citing Bousquet et al., *A Theory of Universal Learning*, §1.4.

## Sources

- O. Bousquet, S. Hanneke, S. Moran, R. van Handel, A. Yehudayoff, "A Theory of Universal Learning", STOC (2021), arXiv:2011.04483, Definition 1.7 and Section 1.4.
