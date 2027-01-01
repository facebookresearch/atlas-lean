# Cherry picking

Let $T$ be a rooted phylogenetic tree, given by its family of clusters (the
sets of leaves below its vertices), and $(x, y)$ an ordered pair. If $\{x, y\}$ is a cherry of $T$
(two distinct elements $x$ and $y$ whose singletons are clusters, every other cluster containing
both or neither), cherry picking $(x, y)$ replaces $T$ by the family of the nonempty sets
$C \setminus \{x\}$ for the clusters $C$ of $T$; otherwise it leaves $T$ unchanged.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (§2)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), where cherry picking $(x, y)$ from a tree $T$ gives $T \setminus x$, obtained by removing the leaf $x$ with the edge into it and then, when the former parent of $x$ is left with one child, suppressing that parent (or, at the root, removing it with its remaining edge), when $\{x, y\}$ is a cherry, a pair of leaves with the same parent, and leaves $T$ unchanged otherwise.
