# Attaching leaves can lower the least weight of a cherry-picking sequence

Given
$X = \{0, \dots, n - 1\}$ with $n \ge 2$ and a nonempty finite set $\mathcal P$ of rooted
phylogenetic $X$-trees, not necessarily binary (rooted trees with leaf set $X$ in which every vertex
other than a leaf has at least two children), each given by its family of clusters, the sets of
leaves below its vertices: nonempty subsets of $X$, among them $X$ and every singleton, any two of
them nested or disjoint, let $s(\mathcal P)$ be the least weight of a cherry-picking sequence of
$\mathcal P$ and $s_+(\mathcal P)$ the least weight of a leaf-added cherry-picking sequence of
$\mathcal P$. A cherry-picking sequence of $\mathcal P$ is a sequence
$(x_1, y_1), \dots, (x_s, y_s), (x_{s+1}, -)$ with entries in $X$ and $x_i \ne y_j$ for all
$1 \le i < j \le s$ such that cherry picking the pairs in this order from each tree of $\mathcal P$
leaves the family whose only cluster is $\{x_{s+1}\}$, where cherry picking $(x, y)$ replaces a tree
by the family of the nonempty sets $C \setminus \{x\}$ for its clusters $C$ when $\{x, y\}$ is a
cherry (two distinct elements $x$ and $y$ whose singletons are clusters, every other cluster
containing both or neither), and does nothing otherwise; its weight is $s + 1 - |X|$. For a finite
set $Z$ of auxiliary leaves disjoint from $X$, a leaf-added cherry-picking sequence of $\mathcal P$
is a cherry-picking sequence, with entries in $X \cup Z$, of a set of trees obtained from
$\mathcal P$ by attaching the elements of $Z$ in turn to each tree as new leaves, where a new leaf
$z$ is attached to a tree by choosing a cluster $A$ and adding $z$ to the clusters strictly
containing $A$, together with the new clusters $A \cup \{z\}$ and $\{z\}$, or, when $|A| \ge 2$,
adding $z$ to the clusters containing $A$, together with the new cluster $\{z\}$; its weight is
$s + 1 - (|X| + |Z|)$.

Whenever both least values exist, $s_+(\mathcal P) \le s(\mathcal P)$; and for some such $n$ and
$\mathcal P$ both exist and $s_+(\mathcal P) < s(\mathcal P)$.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (§2, p. 11, and Figure 2)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified).
