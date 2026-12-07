# Cover characterization of normal networks

This page asks how to recognize, from the cover of a tree-child labellable network listed in labelling order, whether the network is normal, that is, has no shortcuts.

**Setting.** A rooted phylogenetic network on leaves $[n]=\{1,\dots,n\}$ is *labellable* if no two non-leaf vertices have the same set of children; order finite sets of integers by $A \prec B$ if $A \subset B$ or $\min(A\setminus B) < \min(B\setminus A)$, and label the non-root non-leaf vertices by $n+1,\dots,m$ in turn, the $i$-th label going to the vertex whose children set is $\prec$-minimal among the unlabelled vertices all of whose children are already labelled. This turns the network into its *cover* $\mathcal C$, the collection of children-label sets of all non-leaf vertices, the root included, a family of subsets of $[m]=\{1,\dots,m\}$ whose union is $[m]$; $|\mathcal C|$ denotes its number of sets. Conversely, the *labelling order* of a cover lists it as $C_1,\dots,C_{|\mathcal C|}$, where $C_i$ is the $\prec$-minimal set not yet listed that is contained in $[n+i-1]$; $C_i$ is the children set of the vertex labelled $n+i$ for $i < |\mathcal C|$, and $C_{|\mathcal C|}$ that of the root $\rho$; this vertex label is the *label* of the set. Labellable networks are in bijection with *expanding covers*: covers of $[m]$ in which, with $n=m-|\mathcal C|+1$, no element of $[n]$ appears twice and, for each $i=1,\dots,|\mathcal C|$, at least $i$ sets lie in $[n+i-1]$. The *network* of an expanding cover $\mathcal C$ is the labellable network whose cover is $\mathcal C$. An integer appearing in two or more sets is a reticulation. For a cover in labelling order, a *backtrack* for $x \in [m]$ is a sequence of sets $S_1,\dots,S_t$ of $\mathcal C$ such that the label of some set containing $x$ lies in $S_1$ and the label of $S_i$ lies in $S_{i+1}$ for $i < t$ (a path from $x$ towards the root). A network is *tree-child* if every non-leaf vertex has a non-reticulate child. A *shortcut* is an arc $(u,v)$ for which there is another directed path from $u$ to $v$, and a network is *normal* if it is tree-child without shortcuts.

**Theorem.** Let $\mathcal C$ be an expanding cover in labelling order and $N$ its network. If $N$ is tree-child, then $N$ is normal (tree-child without shortcuts) iff for every $x \in [m]$ no backtrack for $x$ has a set containing $x$.

## Expansion

Shortcuts (an arc parallel to a directed path) appear in the cover as a backtrack that returns to a set containing the starting element.

## Sources

- Andrew Francis, Daniele Marchei and Mike Steel, "Phylogenetic network classes through the lens of expanding covers", Journal of Mathematical Biology 88 (2024), 58, <https://doi.org/10.1007/s00285-024-02075-y>; numbering as in arXiv:2306.06519: Corollary 5.3.
