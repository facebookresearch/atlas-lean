# Locality of reconciliation costs under an NNI

This page concerns the cost matrix of the dynamic program that reconciles a gene tree with a subdivided species tree. It asks which entries of this matrix can change when the gene tree is modified by a nearest-neighbour interchange.

**Setting.** Let $G$ be a rooted binary gene tree, $S$ a rooted dated species tree and $S'$ its subdivision (a vertex inserted on each branch at every speciation time, so that contemporaneous lineages are explicit). Let $V(G)$ and $V(S')$ be their vertex sets. A reconciliation maps each gene node to a sequence of vertices of $S'$ annotated with events: speciation, duplication, horizontal transfer, loss, and the combined transfer-loss ($TL$) event. Each event type has a non-negative cost. The matrix $c : V(G) \times V(S') \to \mathbb{R}_{\ge 0}$, with $c(u,x)$ the minimum cost of reconciling the subtree $G_u$ of $G$ rooted at $u$ with $u$ mapped to $x$, is filled by a dynamic program in which $c(u,\cdot)$ depends only on $c(u,\cdot)$ and on $c$ at the children of $u$.

A nearest-neighbour interchange (NNI) on an internal edge $(w,v)$ of $G$, where $w$ is the parent of $v$, swaps one of the two subtrees attached to $v$ with the subtree rooted at the sibling of $v$. A node $z$ is an ancestor of $v$ when $z$ lies on the path from $v$ to the root of $G$, $v$ included.

**Lemma.** Let $G'$ be obtained from $G$ by a nearest-neighbour interchange (NNI) on an edge $(w,v)$, and let $c'$ be its cost matrix. For every node $z$ of $G$ that is not an ancestor of $v$, and every vertex $x$ of $S'$, $c(z,x) = c'(z,x)$.

## Expansion

An NNI on $(w,v)$ changes the descendant sets only of $v$'s ancestors, and every cell $c(z,x)$ depends on $z$ and its descendants alone, which gives the lemma.

## Sources

- T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon, V. Berry, "Reconciliation and local gene tree rearrangement can be of mutual profit", Algorithms for Molecular Biology 8 (2013) 12, Lemma 2, <https://doi.org/10.1186/1748-7188-8-12>, PMCID PMC3871789.
