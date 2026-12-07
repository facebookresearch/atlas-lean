# Implicit subcolorings define convex subcolorings

This page concerns a leaf-colored rooted tree and local choices, at each internal node, of how cut colors are allocated to the child subtrees. It asks whether the subcoloring read off from such compatible local choices is always convex. The maximum convex subcoloring recursion relies on this.

**Setting.** Let $T$ be a rooted phylogenetic tree with leaf set $L(T)$, let $C$ be a finite set of colors, and let $\chi:F\to C$, $F\subseteq L(T)$, be a leaf coloring (e.g. taxonomic labels at a fixed rank). A color is **cut** by an edge if a leaf of that color occurs on both sides of the edge; for a coloring, $\tilde\chi(e)$ is the set of its colors cut by the edge $e$. A coloring is **convex** if $|\tilde\chi(e)|\le1$ for every edge $e$ (each color occupies a connected region). A subcoloring restricts $\chi$ to $G\subseteq F$.

**Color allocations.** For an internal node $i$, let $t(i)$ be the ordered tuple of its children, with $t(i)_j$ its $j$-th child. For any non-root node $j$, let $\kappa(j)$ be the colors of $\chi$ cut by the edge above $j$; at the root, $\kappa$ is empty. An almost partition of $Y\subseteq C$ is $(b,\pi)$ with $b\in C$ and $\pi=(\pi_1,\dots,\pi_k)$ a tuple of color sets, such that $\bigcup_j\pi_j=Y$ and $\bigcup_{j<j'}\pi_j\cap\pi_{j'}\subseteq\{b\}$. A legal allocation at $i$ for a set $X\subseteq\kappa(i)$ entering from above and parent color $c\in C$ is an almost partition $(b,\pi)$ of the colors in play $X\cup\big(\bigcup_{j\in t(i)}\kappa(j)\setminus\kappa(i)\big)$ with $\pi_j\subseteq\kappa(t(i)_j)$ for every $j$ and $b=c$ whenever $c\in X$. Write $\Delta(i,c,X)$ for the set of these allocations, and $\Delta(i)$ for their union over all $c$ and $X$.

**Implicit subcolorings.** An implicit subcoloring is a choice of allocations $(b(i),\pi(i))\in\Delta(i)$ at all internal nodes $i$ that is compatible: for every internal child $k=t(i)_j$ of $i$, $(b(k),\pi(k))\in\Delta(k,b(i),\pi(i)_j)$. When $t(i)_j$ is a leaf, $\pi(i)_j\subseteq\kappa(t(i)_j)$ is empty or the leaf's own color. The implicit subcoloring defines the subcoloring of $\chi$ that keeps the color of a leaf $t(i)_j$ exactly when $\pi(i)_j\neq\emptyset$.

**Proposition.** Every compatible choice of legal allocations at all internal nodes (an implicit subcoloring) defines a convex subcoloring of $\chi$. This is the proved half of the statement "Every compatible choice of legal allocations at all internal nodes (an implicit subcoloring) defines a convex subcoloring, and every convex subcoloring arises this way". The source asserts the second half, the converse, only in the text before Proposition 1 and without proof, so the converse is not claimed here.

## Expansion

Convexity fails exactly when an edge carries two colors, which the almost-partition condition forbids locally: two child subtrees may share only the node's own color $b$, and that color is forced to propagate along any path where it appears above and below.

## Sources

- F. A. Matsen, A. Gallagher, "Reconciling taxonomy and phylogenetic inference: formalism and algorithms for describing discord and inferring taxonomic roots", Algorithms for Molecular Biology 7:8 (2012), Proposition 1 (the converse only asserted, without proof, in the text just before it), <https://doi.org/10.1186/1748-7188-7-8>, PMCID: PMC3384453.
