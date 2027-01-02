# Definition of taxonomic roots

This page defines where to root an unrooted phylogenetic tree whose leaves carry taxonomic labels. The definition uses the arrows that the taxonomic rank function induces on the tree, and it stays meaningful when the tree disagrees with the taxonomy.

**Setting.** A **rank function** on a leaf set $U$ is a map $\mathrm{rk}:2^U\to\mathbb N$ with $\max\{\mathrm{rk}(A),\mathrm{rk}(B)\}\le\mathrm{rk}(A\cup B)$. Here $\mathrm{rk}(A)$ is the rank of the most specific taxon containing all labels in $A$, and the inequality implies monotonicity under inclusion. Let $T$ be an unrooted tree with leaf set $U$. For a subtree $S$, $\mathrm{rk}(S)$ is the rank of its leaf set. For a node $x$ of $T$, $\Psi(x;T)$ is the set of subtrees obtained by deleting $x$. An **arrow** on an edge $\{x,y\}$ is an ordered pair $(x,y)$, where $x$ is its origin.

**Induced arrow tree.** At each internal node $x$, sort the ranks $r_1\le\dots\le r_m$ of the subtrees in $\Psi(x;T)$. Place an arrow $(x,y)$ towards the root $y$ of every subtree attaining the maximum rank $r_m$. Leaves point to their neighbour. A node that is the origin of two or more arrows is a **multi arrow node (MAN)**. An edge carrying arrows in both directions is a **bi-arrow edge**.

**Definition.** The taxonomic roots are the MANs if any exist, otherwise the two endpoints of the bi-arrow edge.

## Remarks

The source's claims beyond the statement above. A naive definition calls $x$ a delicate taxonomic root of $T$ if it minimizes the subrank $\mathrm{subrk}(x;T)=\max_{S\in\Psi(x;T)}\mathrm{rk}(S)$; if the tree is not convex at the subrank of a delicate taxonomic root, then every internal node is a delicate taxonomic root (section "Taxonomic rooting", Definition 14).

## Sources

- F. A. Matsen, A. Gallagher, "Reconciling taxonomy and phylogenetic inference: formalism and algorithms for describing discord and inferring taxonomic roots", Algorithms for Molecular Biology 7:8 (2012), Definitions 13–20, <https://doi.org/10.1186/1748-7188-7-8>, PMCID: PMC3384453.
