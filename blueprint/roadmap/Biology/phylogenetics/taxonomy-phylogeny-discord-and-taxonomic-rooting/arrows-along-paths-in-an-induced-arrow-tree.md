# Arrows along paths in an induced arrow tree

This page considers the arrows that a taxonomic rank function induces on an unrooted phylogenetic tree. It asks how an arrow on one edge constrains the arrows on another edge that lies further along the same path.

**Setting.** A **rank function** on a leaf set $U$ is a map $\mathrm{rk}:2^U\to\mathbb N$ with $\max\{\mathrm{rk}(A),\mathrm{rk}(B)\}\le\mathrm{rk}(A\cup B)$. Here $\mathrm{rk}(A)$ is the rank of the most specific taxon containing all labels in $A$, and the inequality implies monotonicity under inclusion. Let $T$ be an unrooted tree with leaf set $U$. For a subtree $S$, $\mathrm{rk}(S)$ is the rank of its leaf set. For a node $x$ of $T$, $\Psi(x;T)$ is the set of subtrees obtained by deleting $x$. An **arrow** on an edge $\{x,y\}$ is an ordered pair $(x,y)$, where $x$ is its origin and the arrow points from $x$ towards $y$.

**Induced arrow tree.** At each internal node $x$, sort the ranks $r_1\le\dots\le r_m$ of the subtrees in $\Psi(x;T)$. Place an arrow $(x,y)$ towards the root $y$ of every subtree attaining the maximum rank $r_m$. Leaves point to their neighbour. All arrows below are arrows of this induced arrow tree.

Let $e_1=\{u,v\}$ and $e_2=\{w,z\}$ be edges of $T$ such that the path from $u$ to $z$ passes through $v$ and $w$. An arrow on $e_2$ **points away from** $e_1$ if it is $(w,z)$. An arrow on $e_1$ **points towards** $e_2$ if it is $(u,v)$.

**Lemma.** If an arrow on edge $e_2$ points away from edge $e_1$, then $e_1$ carries an arrow pointing towards $e_2$.

## Expansion

An arrow from $x$ towards a subtree means that subtree contains the most taxonomically diverse part of the tree as seen from $x$. Monotonicity of the rank function makes arrows consistent along paths.

## Sources

- F. A. Matsen, A. Gallagher, "Reconciling taxonomy and phylogenetic inference: formalism and algorithms for describing discord and inferring taxonomic roots", Algorithms for Molecular Biology 7:8 (2012), Lemma 1 and Corollary 1, <https://doi.org/10.1186/1748-7188-7-8>, PMCID: PMC3384453.
