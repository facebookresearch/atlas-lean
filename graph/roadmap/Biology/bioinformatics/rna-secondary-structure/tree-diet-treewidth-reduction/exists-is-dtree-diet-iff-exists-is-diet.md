# Tree-diets and diet-valid colorings lose the same edges

Let `T` be a rooted tree of
bags whose bags containing each vertex are connected, let `G` be a graph on the vertex type, let
`d` be a natural number and let `L` be a set of edges. Some `d`-tree-diet of `T` loses exactly
the edges `L` of `G` if and only if some `d`-diet-valid coloring of `T` leaves exactly the edges
`L` of `G` unrealizable, that is, lost by its green tree.

## Remarks

The source's claims beyond the statement above. Proposition 1 of Marchand, Ponty and Bulteau starts from a tree
decomposition of $G$ of width $w$ and a target width $w' < w$. It recasts Tree-Diet
as maximizing the number of realizable edges over $(w - w')$-diet-valid colorings.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, Proposition 1 and its proof.
