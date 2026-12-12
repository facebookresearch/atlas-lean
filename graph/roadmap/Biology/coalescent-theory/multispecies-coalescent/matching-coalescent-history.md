# Matching Coalescent History

A **matching coalescent history** of a rooted binary species tree `t`, for the gene tree with
the same labeled topology: a map `h` from the internal nodes of `t` (the gene-tree coalescences)
to the branches of `t` such that
(a) every leaf that descends from an internal node `k` descends from the branch `h k`, and
(b) whenever `k₂` descends from (or is) `k₁`, the branch `h k₂` descends from or coincides with
`h k₁`.
Branches are indexed by nodes: the branch of a node is the one immediately above it, and the
root's branch is the root branch. A leaf or node at address `v` descends from the branch of the
node at address `u` exactly when `u` is a prefix of `v`.
