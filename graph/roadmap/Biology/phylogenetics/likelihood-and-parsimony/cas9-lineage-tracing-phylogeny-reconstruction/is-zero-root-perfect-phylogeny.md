# Is Zero Root Perfect Phylogeny

A zero-root perfect phylogeny for the matrix `M` with unedited state `s₀`: `H` is a
hierarchy on the cells (`IsHierarchy Finset.univ H`), and some assignment `σ` of states to its
clusters satisfies `ValidStates M s₀ H σ` (the root unedited, the leaves the rows of `M`, an
edited character keeping its state at every descendant, each mutation arising on at most one
edge). The nodes are clusters, leaves are singletons, and edges are immediate strict
inclusions, so internal nodes have at least two children and there is no edge above the root.
