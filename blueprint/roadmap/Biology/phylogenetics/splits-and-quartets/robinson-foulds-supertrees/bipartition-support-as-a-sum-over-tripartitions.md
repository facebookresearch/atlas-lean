# Bipartition support as a sum over tripartitions

This page is about the bipartition support that a set of unrooted source trees gives to a rooted binary tree. It asks how this support can be written in terms of the internal nodes of the tree, each seen through the pair of clades below it, which is the basis of a dynamic program over clades.

Let $\mathcal{T}$ be a finite set of unrooted source trees (polytomies allowed) with leafsets $L(t) \subseteq S = \bigcup_{t \in \mathcal{T}} L(t)$. Deleting an edge of a source tree $t$ with leafset $S'$ splits $S'$ into two sets $U'$ and $V'$, the bipartition $[U', V']$. Let $T$ be a rooted binary tree on $Y \subseteq S$. For $Q \subseteq Y$, $T|_Q$ is the restriction of $T$ to $Q$ with degree-two nodes suppressed, and a clade of $T$ is the set of all leaves below some node. A source bipartition $[U', V']$ supports $T$ if $T|_{S'}$ has $U'$ or $V'$ as a clade, and the bipartition support of $\mathcal{T}$ for $T$ is the total number of source-tree bipartitions that support $T$.

Each internal node $v$ of $T$, with child clades $A_1, A_2$, defines a tripartition $(A_1, A_2, Y \setminus (A_1 \cup A_2))$, and $\mathrm{Trip}(T)$ is the set of tripartitions defined by the nodes of $T$. A source bipartition is mapped to the tripartition of the node it is assigned to by the rule of [Unique node for each supporting bipartition](unique-node-for-each-supporting-bipartition.md): when $T|_{S'}$ has $U'$ but not $V'$ as a clade, the first node on the path from the MRCA (most recent common ancestor) of $U'$ towards the root with a leaf of $V'$ below it; when $T|_{S'}$ has both as clades, the MRCA of $U' \cup V'$. For disjoint clades $A_1, A_2$, a tripartition of the form $(A_1, A_2, Z)$ is one whose first two parts are $A_1$ and $A_2$, with $Z$ any third part.

**Theorem.** With $\mathrm{support}(A_1, A_2)$ the number of source bipartitions mapped to a tripartition of the form $(A_1, A_2, Z)$, the bipartition support of $\mathcal{T}$ for $T$ is
$$\sum_{(A_1, A_2, A_3) \in \mathrm{Trip}(T)} \mathrm{support}(A_1, A_2).$$

## Depends on

- [Unique node for each supporting bipartition](unique-node-for-each-supporting-bipartition.md)

## Proof depends on

- [Unique node for each supporting bipartition](unique-node-for-each-supporting-bipartition.md)

## Expansion

Each supporting source bipartition is assigned to exactly one node of $T$, and each other source bipartition to no node, so every supporting bipartition is counted exactly once. Because $\mathrm{support}(A_1, A_2)$ depends only on the two child clades, this is what makes a dynamic program over clades possible.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained exact optimization", Bioinformatics 33 (2017), Section 2.1, Definition 1 and Theorem 1, <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).
