# Every node points towards a multi arrow node

This page considers the arrows that a taxonomic rank function induces on an unrooted phylogenetic tree. It asks how the arrows at the other nodes are directed when some node is the origin of several arrows.

**Setting.** A **rank function** on a leaf set $U$ is a map $\mathrm{rk}:2^U\to\mathbb N$ with $\max\{\mathrm{rk}(A),\mathrm{rk}(B)\}\le\mathrm{rk}(A\cup B)$. Here $\mathrm{rk}(A)$ is the rank of the most specific taxon containing all labels in $A$, and the inequality implies monotonicity under inclusion. Let $T$ be an unrooted tree with leaf set $U$. For a subtree $S$, $\mathrm{rk}(S)$ is the rank of its leaf set. For a node $x$ of $T$, $\Psi(x;T)$ is the set of subtrees obtained by deleting $x$. An **arrow** on an edge $\{y,z\}$ is an ordered pair $(y,z)$, where $y$ is its origin. A node $y$ *has* an arrow when $y$ is that arrow's origin. For nodes $y\ne x$, an arrow $(y,z)$ **points towards** $x$ if $z$ lies on the path from $y$ to $x$.

**Induced arrow tree.** At each internal node $x$, sort the ranks $r_1\le\dots\le r_m$ of the subtrees in $\Psi(x;T)$. Place an arrow $(x,y)$ towards the root $y$ of every subtree attaining the maximum rank $r_m$. Leaves point to their neighbour. A node that is the origin of two or more arrows is a **multi arrow node (MAN)**.

**Proposition.** If $x$ is a MAN, every node $y\ne x$ has an arrow pointing towards $x$.

## Expansion

Monotonicity of the rank function makes arrows consistent along paths, so all arrows not originating in the root set point towards it.

## Sources

- F. A. Matsen, A. Gallagher, "Reconciling taxonomy and phylogenetic inference: formalism and algorithms for describing discord and inferring taxonomic roots", Algorithms for Molecular Biology 7:8 (2012), Proposition 2, <https://doi.org/10.1186/1748-7188-7-8>, PMCID: PMC3384453.
