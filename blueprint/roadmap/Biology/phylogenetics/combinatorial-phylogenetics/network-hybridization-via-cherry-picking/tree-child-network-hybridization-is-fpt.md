# Tree-child Network Hybridization is FPT

This page asks how fast one can find a tree-child network that displays a given set of tree-child networks, when the reticulation number allowed for that network is bounded by a parameter $k$.

**Definitions.** A rooted phylogenetic network on a finite set of taxa $X$ is a directed acyclic graph with a single root. Its leaves (nodes of out-degree $0$) are labelled bijectively by $X$, and its other nodes are tree nodes (in-degree $1$) or reticulations. Networks need not be binary: a reticulation is a node of in-degree greater than $1$ and out-degree $1$. The **reticulation number** $r(N)$ of a network $N$ is the number of reticulation edges (edges into reticulations) minus the number of reticulations, so a reticulation of in-degree $j$ contributes $j-1$. A rooted phylogenetic network on taxa $X$ is *tree-child* if every non-leaf node has a child that is not a reticulation. A network $N$ *displays* $N'$ if $N'$ is obtained from $N$ by deleting reticulation edges, removing leaves, suppressing degree-2 nodes and contracting edges. **Tree-child Network Hybridization**: given a set $\mathcal N$ of tree-child networks, find a tree-child network displaying all of them with minimum reticulation number. A pair of leaves $(x,y)$ is a *cherry* if $x,y$ share a parent. It is a *reticulated cherry* if the parent of $x$ is a reticulation and the parent of $y$ is a parent of that reticulation. Both are *reducible pairs*. A **tree-child sequence** (TCS) is a sequence of ordered leaf pairs such that the second coordinate of each pair appears later as a first coordinate or as the second coordinate of the last pair, and no first coordinate is reused later as a second coordinate. Its weight is $w(S)=|S|-|X|+1$. Here $|X|$ is the number of taxa, $|\mathcal N|$ is the number of input networks, $|S|$ is the number of pairs in $S$, and $\mathrm{poly}(|X|,|\mathcal N|)$ is a polynomial in $|X|$ and $|\mathcal N|$.

**Theorem.** Let $\mathcal N$ be a set of tree-child networks on taxa $X$, and let $k$ be a non-negative integer. If some tree-child network with reticulation number at most $k$ displays $\mathcal N$, one can be found in time $O\big((8k)^k\cdot\mathrm{poly}(|X|,|\mathcal N|)\big)$; the problem is fixed-parameter tractable in $k$.

## Expansion

The algorithm branches on reducible pairs. Pairs that are reducible in every network still containing $x$ ("trivial pairs") can be reduced first without loss. Once none remain, the total number of reducible pairs across $\mathcal N$ is at most $8k$, which extends the bound of $4k$ cherries for sets of trees. Each branching step picks one of at most $8k$ pairs and increases the weight, so the search tree has at most $(8k)^k$ leaves.

## Sources

- Remie Janssen, Mark Jones, Yukihiro Murakami, "Combining Networks using Cherry Picking Sequences", arXiv:1912.03999 (2019), Section 4.2, Theorem 1, <https://doi.org/10.48550/arXiv.1912.03999>.
