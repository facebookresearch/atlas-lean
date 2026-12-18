# Semple-Steel MinCut supertree theorem

The MinCut supertree method, which generalizes the BUILD algorithm by cutting a minimum-weight set of edges when the Aho graph is connected, always returns a tree in polynomial time and preserves every clade and nesting shared by all input trees.

Let $T_1,\dots,T_k$ be rooted phylogenetic trees with leaf sets $X_i$ and $X=\bigcup X_i$. For $S\subseteq X$ with $\lvert S\rvert\ge3$, the weighted Aho graph $[S]$ has vertex set $S$, an edge $ab$ having weight equal to the number of input trees in which $a$ and $b$ lie below a common child of the root of the restriction to $S$. If $[S]$ is disconnected, MinCut recurses on its components. Otherwise it forms $[S]^{\max}$ by contracting all edges of weight $k$, the total number of input trees; it deletes from $[S]$ every edge that belongs to some minimum-weight edge cut of $[S]^{\max}$, and recurses on the components of the result. Sets of size at most $2$ become leaves or cherries.

**Theorem (Semple–Steel, 2000).** Under the hypotheses above, MinCut runs in time polynomial in $\lvert X\rvert$ and $\sum_i\lvert T_i\rvert$ and returns a rooted tree $T$ on $X$; if the inputs are compatible then $T$ displays every $T_i$, and every set $C\subseteq\bigcap_iX_i$ that is a cluster of every input tree $T_i$ is a cluster of $T$:

$$
C\subseteq\textstyle\bigcap_iX_i\ \text{and}\ C\in\mathcal C(T_i)\ \text{for all }i\ \implies\ C\in\mathcal C(T) .
$$

An edge has weight $k$ exactly when its endpoints lie below a common child of the restricted root in every input tree; this relation is an equivalence relation, and since each restricted root has at least two children whenever an input tree contains two leaves of $S$, $[S]^{\max}$ has at least two vertices and a minimum cut exists. Deleting every edge of some minimum cut makes the output independent of tie-breaking; if the Aho graph is always disconnected, MinCut coincides with the BUILD algorithm. The hypothesis is that $C$ is a cluster of each input tree on its full leaf set, not merely of its restriction to the common leaves.

## Depends on

- [A rooted binary tree is determined by its triplets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/eq-of-displays-triplet-iff.md)

## Proof depends on

- [A rooted binary tree is determined by its triplets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/eq-of-displays-triplet-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Weighted Aho graph from input rooted trees.
2. Minimum cut step generalizing BUILD.
3. Polynomial time and proofs of the clade- and nesting-preservation properties.

## Sources

- [C. Semple and M. Steel, *A supertree method for rooted trees*, Discrete Applied Mathematics (2000)](https://doi.org/10.1016/s0166-218x(00)00202-x)
