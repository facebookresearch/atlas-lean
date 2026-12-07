# Unique node for each supporting bipartition

This page is about a rule that assigns each source-tree bipartition to a node of a rooted binary tree, so that bipartition support can be counted node by node. It asks which node a bipartition is assigned to, and when it is assigned to a node at all.

Let $\mathcal{T}$ be a finite set of unrooted source trees (polytomies allowed) with leafsets $L(t) \subseteq S = \bigcup_{t \in \mathcal{T}} L(t)$. Deleting an edge of a source tree $t$ with leafset $S'$ splits $S'$ into two sets $U'$ and $V'$, the bipartition $[U', V']$. Let $T$ be a rooted binary tree on $Y$ with $S' \subseteq Y \subseteq S$. For $Q \subseteq Y$, $T|_Q$ is the restriction of $T$ to $Q$ with degree-two nodes suppressed. A clade of a rooted tree is the set of all leaves below some node, and the MRCA of a set of leaves is its most recent common ancestor. The bipartition $[U', V']$ supports $T$ if $T|_{S'}$ has $U'$ or $V'$ (or both) as a clade.

**Tripartitions.** Each internal node $v$ of $T$, with child clades $A_1, A_2$, defines a tripartition $(A_1, A_2, Y \setminus (A_1 \cup A_2))$; the tripartitions $(A_1, A_2, A_3)$ and $(A_2, A_1, A_3)$ are equivalent and both correspond to $v$.

**Assignment rule.** If $T|_{S'}$ has $U'$ but not $V'$ as a clade, follow the path from the MRCA of $U'$ towards the root to the first node $w$ that has at least one leaf of $V'$ below it, and assign $[U', V']$ to $w$; when there is no such node, $[U', V']$ is assigned to no node. If $T|_{S'}$ has both $U'$ and $V'$ as clades, assign $[U', V']$ to the MRCA of $U' \cup V'$.

**Lemma.** A supporting source bipartition $[U', V']$ is assigned to the unique node defining a tripartition $(A_1, A_2, A_3)$ with
$$U' \subseteq A_1, \qquad V' \cap A_1 = \emptyset, \qquad V' \cap A_2 \neq \emptyset,$$
and to no node if it does not support $T$ (Lemma 1); the assignment depends only on $(A_1, A_2)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The assignment rule sends a bipartition whose side $U'$ is a clade of $T|_{S'}$ to the first ancestor of $U'$ that also sees a leaf of $V'$ (or to the most recent common ancestor of $U' \cup V'$ when both sides are clades), so each supporting bipartition is counted exactly once.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact optimization", Bioinformatics 33 (2017), Section 2.1, Lemma 1, <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).
