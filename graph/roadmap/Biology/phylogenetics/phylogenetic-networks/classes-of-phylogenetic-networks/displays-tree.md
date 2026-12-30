# Display of a rooted phylogenetic tree by a phylogenetic network

Let $X$ be a finite set of
natural numbers, $N$ a phylogenetic network whose leaves are labelled by natural numbers, and $T$ a
rooted phylogenetic tree with leaf set $X$, given by its clusters (the sets of leaves below its
vertices). Then $N$ displays $T$ when some binary refinement $T'$ of $T$ (a rooted binary
phylogenetic tree whose leaf set is $X$ and of which every cluster of $T$ is a cluster) embeds in
$N$: the vertices of $T'$ map to vertices of $N$, each leaf to the leaf of $N$ with the same label,
and the edges of $T'$ to directed paths of $N$ from the image of their upper end to the image of
their lower end, no two paths sharing an edge.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (§1)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), where $N$ displays $T$ when removing edges of $N$, its leaves outside $X$ and the vertices thereby left without children, and then suppressing the vertices with one parent and one child, yields a binary refinement of $T$ (a binary tree that gives $T$ when some, possibly none, of its internal edges are contracted).
