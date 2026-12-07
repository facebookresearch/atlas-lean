# Running time of a sequence of NNI evaluations

This page concerns a search over gene trees by nearest-neighbour interchanges, where each candidate tree is scored by its reconciliation cost with a subdivided species tree. It asks how much time a sequence of such evaluations takes when the cost matrix is updated locally.

**Setting.** Let $G$ be a rooted binary gene tree, $S$ a rooted dated species tree and $S'$ its subdivision (a vertex inserted on each branch at every speciation time, so that contemporaneous lineages are explicit). Let $|G|$, $|S|$ and $|S'|$ be their numbers of nodes, $V(G)$ and $V(S')$ their vertex sets, and $h(G)$ the height of $G$, the largest number of ancestors of a node of $G$. A reconciliation maps each gene node to a sequence of vertices of $S'$ annotated with events: speciation, duplication, horizontal transfer, loss, and the combined transfer-loss ($TL$) event. Each event type has a non-negative cost. The full matrix $c : V(G) \times V(S') \to \mathbb{R}_{\ge 0}$, with $c(u,x)$ the minimum cost of reconciling the subtree $G_u$ of $G$ rooted at $u$ with $u$ mapped to $x$, is filled by a dynamic program in which $c(u,\cdot)$ depends only on $c(u,\cdot)$ and on $c$ at the children of $u$.

A nearest-neighbour interchange (NNI) on an internal edge $(w,v)$ of $G$, where $w$ is the parent of $v$, swaps one of the two subtrees attached to $v$ with the subtree rooted at the sibling of $v$. An NNI evaluation computes the cost matrix of the rearranged tree, and so its minimum reconciliation cost.

**Theorem.** Starting from the full matrix for $G$, a sequence of $N$ NNI evaluations can be carried out in total worst-case time $O(|S|^2\,|G| + |S|^2\,h(G)\,N)$, where $h(G)$ is the height of $G$.

## Expansion

Building the initial matrix costs $O(|S'|\,|G|) = O(|S|^2|G|)$ because $|S'| = O(|S|^2)$, and each NNI updates only $O(h(G))$ rows of $O(|S'|)$ cells. Since the average node height of many random tree models is $O(\log |G|)$, the update is typically far cheaper than recomputing all $|G|$ rows.

## Sources

- T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon, V. Berry, "Reconciliation and local gene tree rearrangement can be of mutual profit", Algorithms for Molecular Biology 8 (2013) 12, Methods, analysis of Algorithm 1 (MowgliNNI), <https://doi.org/10.1186/1748-7188-8-12>, PMCID PMC3871789.
