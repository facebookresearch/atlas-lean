# The configuration in which exactly the non-antipodal lineages have coalesced

Let $G$ and
$S$ be planar rooted binary trees, a gene tree and a species tree whose leaves carry the same
labels. This is the root configuration of the matching pair $(G, G)$ (`RootConfig G`) in which a
non-root internal node $u$ of $G$ has coalesced below the root exactly when no two leaves below
$u$ are antipodal for $(G, S)$ (`Antipodal`): every coalescence of two non-antipodal lineages, and
no other, has happened, two lineages being antipodal when some leaf below one and some leaf below
the other are antipodal (Lappo and Rosenberg, Definition 9). Its lineages are the maximal such
nodes and the leaves below none of them, as `cutOf` gives them. This is the configuration
$\mathbf c$ of Lappo and Rosenberg's Theorem 11, whose statement speaks of the coalescence of the
non-antipodal pairs of leaves; their Definition 9 also defines antipodal lineages, and their proof
of Theorem 11 reads the statement with lineages, as here.
