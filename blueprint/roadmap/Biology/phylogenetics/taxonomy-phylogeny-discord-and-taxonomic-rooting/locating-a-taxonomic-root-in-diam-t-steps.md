# Locating a taxonomic root in diam(T) steps

This page considers how to find a taxonomic root of an unrooted, taxonomically labeled phylogenetic tree by walking along the arrows that the rank function induces on the tree. It asks how many steps such a walk needs.

**Setting.** A **rank function** on a leaf set $U$ is a map $\mathrm{rk}:2^U\to\mathbb N$ with $\max\{\mathrm{rk}(A),\mathrm{rk}(B)\}\le\mathrm{rk}(A\cup B)$. Here $\mathrm{rk}(A)$ is the rank of the most specific taxon containing all labels in $A$, and the inequality implies monotonicity under inclusion. Let $T$ be an unrooted tree with leaf set $U$. For a subtree $S$, $\mathrm{rk}(S)$ is the rank of its leaf set. For a node $x$ of $T$, $\Psi(x;T)$ is the set of subtrees obtained by deleting $x$. An **arrow** on an edge $\{x,y\}$ is an ordered pair $(x,y)$, where $x$ is its origin. $\mathrm{diam}(T)$ is the node-diameter of $T$, the number of steps from edge to edge required to traverse the tree.

**Induced arrow tree.** At each internal node $x$, sort the ranks $r_1\le\dots\le r_m$ of the subtrees in $\Psi(x;T)$. Place an arrow $(x,y)$ towards the root $y$ of every subtree attaining the maximum rank $r_m$. Leaves point to their neighbour. A node that is the origin of two or more arrows is a **multi arrow node (MAN)**. An edge carrying arrows in both directions is a **bi-arrow edge**. The **taxonomic roots** are the MANs if any exist, otherwise the two endpoints of the bi-arrow edge. *Following arrows* from a node means repeatedly moving from the current node along an arrow whose origin it is.

**Proposition.** Following arrows from any node reaches a taxonomic root in at most $\mathrm{diam}(T)$ steps.

## Expansion

Monotonicity of the rank function makes arrows consistent along paths, so all arrows not originating in the root set point towards it. This gives the diameter bound for locating a root by walking.

## Sources

- F. A. Matsen, A. Gallagher, "Reconciling taxonomy and phylogenetic inference: formalism and algorithms for describing discord and inferring taxonomic roots", Algorithms for Molecular Biology 7:8 (2012), Proposition 5, <https://doi.org/10.1186/1748-7188-7-8>, PMCID: PMC3384453.
