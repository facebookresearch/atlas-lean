# Cherry-picking sequence

Let $X$ be a finite set and $\mathcal P$ a finite set of rooted
phylogenetic trees, each given by its family of clusters (the sets of leaves below its vertices). A
sequence $\sigma = (x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$, given by its pairs and its last
entry $x_{s+1}$, with all of $x_1, y_1, \dots, x_s, y_s, x_{s+1}$ in $X$, is a cherry-picking
sequence of $\mathcal P$ when $x_i \ne y_j$ for all $1 \le i < j \le s$, and cherry picking
$(x_1, y_1), \dots, (x_s, y_s)$ in this order from each tree of $\mathcal P$ leaves the family whose
only cluster is $\{x_{s+1}\}$; here cherry picking $(x, y)$ replaces a tree by the family of the
nonempty sets $C \setminus \{x\}$ for its clusters $C$ when $\{x, y\}$ is a cherry (two distinct
elements $x$ and $y$ whose singletons are clusters, every other cluster containing both or neither),
and does nothing otherwise.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (§2, with property (P))](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), where the trees of $\mathcal P$ are to be reduced to the single vertex $x_{s+1}$, and where cherry picking $(x, y)$ from a tree $T$ gives $T \setminus x$, obtained by removing the leaf $x$ with the edge into it and then, when the former parent of $x$ is left with one child, suppressing that parent (or, at the root, removing it with its remaining edge), when $\{x, y\}$ is a cherry, a pair of leaves with the same parent, and leaves $T$ unchanged otherwise.
