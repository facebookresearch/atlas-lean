# Unique generation of tree-child networks

This page asks how the tree-child networks with $k+1$ reticulations on $n+1$ labelled leaves arise from smaller tree-child networks. They can come from inserting leaf $n+1$, from inserting a reticulation above it, and from a child rotation. The page also asks whether each network arises in only one way.

**Setting.** For a positive integer $n$, $[1,n]=\{1,\dots,n\}$. A rooted binary phylogenetic network on $[1,n]$ has a root of indegree $0$ and outdegree $1$, tree nodes (indegree $1$, outdegree $2$), reticulations (indegree $2$, outdegree $1$), $n$ labelled leaves, and no parallel edges. A node $u$ is an *ancestor* of a node $v$, and $v$ is *below* $u$, if some directed path from the root to $v$ contains $u$. An edge is a *tree edge* if it enters a tree node or a leaf. The network is *tree-child* if every non-leaf node has a child that is a tree node or a leaf. Let $\mathrm{TCN}_k(n)$ be the set of tree-child networks on $[1,n]$ with $k$ reticulations.

**Operations** on $N\in\mathrm{TCN}_k(n)$:

- *Leaf insertion* $\mathrm{LeafInsert}(N,e,n+1)$: subdivide a tree edge $e$ by a new tree node $w$ and attach leaf $n+1$ as a child of $w$.
- *Reticulation insertion* $\mathrm{RetInsert}(N,e_1,e_2,n+1)$: subdivide tree edges $e_1,e_2$ (possibly $e_1=e_2$) by new nodes $w_1,w_2$, add a reticulation $r$ with parents $w_1,w_2$, and make leaf $n+1$ the child of $r$. When $e_1\neq e_2$, $r$ *straddles* $e_1$ and $e_2$. When $e_1=e_2=e$, $r$ is inserted into $e$.
- *Child rotation* $\mathrm{CRotate}(N,u,r)$: for a reticulation $r$ with parents $u$ (a tree node) and $v$, where $u$ is not an ancestor of $v$, exchange the child of $r$ with the other child of $u$. This is a special case of a rooted nearest-neighbour interchange.

**Theorem.** Every $N\in\mathrm{TCN}_{k+1}(n+1)$ is obtained in exactly one of the following ways:

1. from a unique $M\in\mathrm{TCN}_{k+1}(n)$ by attaching leaf $n+1$ to a tree edge; or
2. from a unique $M\in\mathrm{TCN}_k(n)$ by
   (a) inserting a reticulation $r$ with child $n+1$ into one tree edge or straddling two tree edges;
   (b) inserting $r$ into one tree edge $(u,v)$ and then rotating so that $v$ becomes the child of $r$ and $n+1$ the child of the inserted tree node above $v$; or
   (c) inserting $r$ straddling tree edges $(u',v')$ and $(u'',v'')$ and then rotating so that $v''$ becomes the child of $r$ (allowed if $v''$ is not an ancestor of $v'$), or symmetrically $v'$ (allowed if $v'$ is not an ancestor of $v''$).

## Expansion

This generalizes the classical fact that all phylogenetic trees on $[1,n+1]$ arise exactly once by inserting leaf $n+1$ into every edge of every tree on $[1,n]$. Uniqueness comes from deleting leaf $n+1$. If its parent is a tree node whose sibling is not a reticulation, suppressing the parent undoes a leaf insertion. If its parent is a reticulation, deleting the reticulation and its two parents undoes a reticulation insertion. The case analysis on whether those parents are adjacent separates (a) from (b). If its sibling is a reticulation, a single child rotation first moves $n+1$ under a reticulation, which gives cases (b) and (c). Each step keeps the network acyclic and tree-child.

In case (c) the rotation is $\mathrm{CRotate}$ at the node $w''$ inserted in $(u'',v'')$. This requires that $w''$ is not an ancestor of the other parent $w'$ of $r$, that is, that $v''$ is not an ancestor of $v'$. With the condition "$u''$ (resp. $u'$) is not an ancestor of $u'$ (resp. $u''$)" in its place, some networks arise in no way. For example, take $M$ with root $\rho$ and edges $\rho\to a$, $a\to b$, $a\to3$, $b\to1$, $b\to2$, insert $r$ straddling $(b,1)$ and $(a,3)$, and rotate $3$ under $r$. With that condition, the count of $\mathrm{TCN}_1(4)$ comes out as $222$ rather than $228$.

## Sources

- L. Zhang, "Generating normal networks via leaf insertion and nearest neighbor interchange", *BMC Bioinformatics* 20 (Suppl 20):642 (2019), Theorem 1 (Section "Results", "Main theorems"), <https://doi.org/10.1186/s12859-019-3209-3>, PMCID PMC6915859.
