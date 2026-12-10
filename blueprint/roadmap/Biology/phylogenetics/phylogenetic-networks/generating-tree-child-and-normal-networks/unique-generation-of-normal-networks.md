# Unique generation of normal networks

This page asks how the normal networks with $k+1$ reticulations on $n+1$ labelled leaves arise from smaller normal networks. They can come from inserting leaf $n+1$, from inserting a reticulation above it, and from a child rotation. The page also asks which rotations must be left out so that the result stays normal.

**Setting.** For a positive integer $n$, $[1,n]=\{1,\dots,n\}$. A rooted binary phylogenetic network on $[1,n]$ has a root of indegree $0$ and outdegree $1$, tree nodes (indegree $1$, outdegree $2$), reticulations (indegree $2$, outdegree $1$), $n$ labelled leaves, and no parallel edges. A node $u$ is an *ancestor* of a node $v$, and $v$ is *below* $u$, if some directed path from the root to $v$ contains $u$. An edge is a *tree edge* if it enters a tree node or a leaf, and a *reticulate edge* if it enters a reticulation. The network is *tree-child* if every non-leaf node has a child that is a tree node or a leaf, and *normal* if it is tree-child and the two parents of every reticulation are incomparable (neither is an ancestor of the other). Two edges $(u_1,v_1),(u_2,v_2)$ are incomparable if neither of $v_1,v_2$ is an ancestor of the other. Let $\mathrm{TCN}_k(n)$ be the set of tree-child networks on $[1,n]$ with $k$ reticulations.

**Operations** on $N\in\mathrm{TCN}_k(n)$:

- *Leaf insertion* $\mathrm{LeafInsert}(N,e,n+1)$: subdivide a tree edge $e$ by a new tree node $w$ and attach leaf $n+1$ as a child of $w$.
- *Reticulation insertion* $\mathrm{RetInsert}(N,e_1,e_2,n+1)$: subdivide edges $e_1,e_2$ by new tree nodes $p_1,p_2$, add a reticulation $r$ with parents $p_1,p_2$, and make leaf $n+1$ the child of $r$. Then $r$ *straddles* $e_1$ and $e_2$.
- *Child rotation* $\mathrm{CRotate}(N,u,r)$: for a reticulation $r$ with parents $u$ (a tree node) and $v$, where $u$ is not an ancestor of $v$, exchange the child of $r$ with the other child of $u$. *Rotating $v_1$ to be the child of $r$* after inserting $r$ straddling $e_1=(u_1,v_1)$ and $e_2$ is this rotation at $p_1$: $v_1$ becomes the child of $r$ and $n+1$ the child of $p_1$. Rotating $v_2$ is the same at $p_2$.

**Theorem.** Every normal network in $\mathrm{TCN}_{k+1}(n+1)$ arises either from a unique normal network in $\mathrm{TCN}_{k+1}(n)$ by leaf insertion, or from a unique normal $N\in\mathrm{TCN}_k(n)$ and a pair of incomparable edges $e_1=(u_1,v_1)$, $e_2=(u_2,v_2)$ by inserting $r$ straddling $e_1,e_2$ and optionally rotating $v_1$ (resp. $v_2$) to be the child of $r$. The rotation onto $v_1$ is excluded exactly when $N$ has a reticulate edge $(x,y)$ with $y$ below $v_1$, $x$ not an ancestor of $v_1$, and $x$ an ancestor of $v_2$, and symmetrically for $v_2$.

## Expansion

This generalizes the classical fact that all phylogenetic trees on $[1,n+1]$ arise exactly once by inserting leaf $n+1$ into every edge of every tree on $[1,n]$. For normal networks, deleting $n+1$ preserves normality. A rotation can break the normal condition at an existing reticulation, and the stated exclusion removes exactly those rotations.

## Sources

- L. Zhang, "Generating normal networks via leaf insertion and nearest neighbor interchange", *BMC Bioinformatics* 20 (Suppl 20):642 (2019), Theorem 2 (Section "Results", "Main theorems"), <https://doi.org/10.1186/s12859-019-3209-3>, PMCID PMC6915859.
