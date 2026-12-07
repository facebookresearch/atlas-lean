# Early stopping criterion for NNI evaluation

This page concerns the evaluation of a nearest-neighbour interchange on a gene tree by its reconciliation cost with a subdivided species tree. It asks when the cost update can stop below the root, because the rearranged tree cannot be cheaper.

**Setting.** Let $G$ be a rooted binary gene tree, $S$ a rooted dated species tree and $S'$ its subdivision (a vertex inserted on each branch at every speciation time, so that contemporaneous lineages are explicit). Let $V(G)$ and $V(S')$ be their vertex sets. A reconciliation maps each gene node to a sequence of vertices of $S'$ annotated with events: speciation, duplication, horizontal transfer, loss, and the combined transfer-loss ($TL$) event. Each event type has a non-negative cost. The matrix $c : V(G) \times V(S') \to \mathbb{R}_{\ge 0}$, with $c(u,x)$ the minimum cost of reconciling the subtree $G_u$ of $G$ rooted at $u$ with $u$ mapped to $x$, is filled by a dynamic program in which $c(u,\cdot)$ depends only on $c(u,\cdot)$ and on $c$ at the children of $u$. The minimum reconciliation cost is $C(G,S') = \min_x c(\mathrm{root}(G),x)$.

A nearest-neighbour interchange (NNI) on an internal edge $(w,v)$ of $G$, where $w$ is the parent of $v$, swaps one of the two subtrees attached to $v$ with the subtree rooted at the sibling of $v$. For the resulting tree $G'$, the matrix $c'$ and the cost $C(G',S') = \min_x c'(\mathrm{root}(G'),x)$ are defined as for $G$. A strict ancestor of $w$ is a node other than $w$ on the path from $w$ to the root.

**Theorem.** Let $G'$ be obtained from $G$ by an NNI on an edge $(w,v)$, with cost matrix $c'$, let $u$ be a strict ancestor of $w$ and $u_1$ the child of $u$ on the path to $w$. If $c(u_1,x) \le c'(u_1,x)$ for all $x \in V(S')$, then $c(u,x) \le c'(u,x)$ for all $x \in V(S')$, and consequently $C(G,S') \le C(G',S')$.

## Expansion

The DP recurrences are monotone in the children's cells, so if the rearranged subtree is already no cheaper at $u_1$ for every placement, no ancestor can become cheaper either, and the candidate NNI can be discarded without recomputing up to the root.

## Sources

- T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon, V. Berry, "Reconciliation and local gene tree rearrangement can be of mutual profit", Algorithms for Molecular Biology 8 (2013) 12, Theorem 1 (proof in the Appendix), <https://doi.org/10.1186/1748-7188-8-12>, PMCID PMC3871789.
