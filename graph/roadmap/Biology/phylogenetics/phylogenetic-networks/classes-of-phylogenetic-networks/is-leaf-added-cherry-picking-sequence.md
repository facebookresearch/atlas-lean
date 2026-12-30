# Leaf-added cherry-picking sequence

Let $X$ and $Z$ be disjoint finite sets and $\mathcal P$
a finite set of rooted phylogenetic trees, each given by its family of clusters (the sets of leaves
below its vertices). A sequence $\sigma = (x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$, given by its
pairs and its last entry $x_{s+1}$, is a leaf-added cherry-picking sequence of $\mathcal P$ with the
set $Z$ of auxiliary leaves when it is a cherry-picking sequence, with entries in $X \cup Z$, of a
set of trees obtained from $\mathcal P$ by attaching the elements of $Z$ in turn to each tree as new
leaves: $x_i \ne y_j$ for all $1 \le i < j \le s$, and cherry picking
$(x_1, y_1), \dots, (x_s, y_s)$ in this order from each of these trees leaves the family whose only
cluster is $\{x_{s+1}\}$. Here a new leaf $z$ is attached to a tree by choosing a cluster $A$ and
adding $z$ to the clusters strictly containing $A$, together with the new clusters $A \cup \{z\}$
and $\{z\}$, or, when $|A| \ge 2$, adding $z$ to the clusters containing $A$, together with the new
cluster $\{z\}$; and cherry picking $(x, y)$ replaces a tree by the family of the nonempty sets
$C \setminus \{x\}$ for its clusters $C$ when $\{x, y\}$ is a cherry (two distinct elements $x$ and
$y$ whose singletons are clusters, every other cluster containing both or neither), and does nothing
otherwise.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (§2)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), where a new leaf $z$ is attached to a tree in one of three ways: placing a new vertex inside an edge and hanging $z$ from it, putting a new root above the old one with the old root and $z$ as its children, or hanging $z$ from an interior vertex, and where cherry picking $(x, y)$ from a tree $T$ gives $T \setminus x$, obtained by removing the leaf $x$ with the edge into it and then, when the former parent of $x$ is left with one child, suppressing that parent (or, at the root, removing it with its remaining edge), when $\{x, y\}$ is a cherry, a pair of leaves with the same parent, and leaves $T$ unchanged otherwise.
