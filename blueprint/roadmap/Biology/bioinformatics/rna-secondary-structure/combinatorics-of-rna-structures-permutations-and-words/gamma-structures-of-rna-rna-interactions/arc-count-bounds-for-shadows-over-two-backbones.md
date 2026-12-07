# Arc-count bounds for shadows over two backbones

This page relates the size of a shadow over two backbones to its genus. A shadow is the reduced picture of an RNA-RNA interaction structure. The page asks which numbers of arcs a shadow of a given genus can have.

**Definitions.** A diagram over $b$ backbones is a set of arcs on $b$ horizontally placed, oriented backbones such that each vertex lies in at most one arc (each nucleotide forms at most one base pair). For two RNA strands $R$ (first) and $S$, arcs may join two vertices of one strand, or one vertex of $R$ with one of $S$ (interaction arcs). A **stack** is a maximal set of parallel arcs $(i,j),(i+1,j-1),\dots$. A **shadow** is a diagram with no non-crossing arcs and no isolated vertices in which every stack has size one. Collapse each backbone of a diagram to one vertex. This gives a fatgraph, and its oriented surface has $r$ boundary components. Here the genus $g$ of a shadow over $b$ backbones with $n$ arcs and $r$ boundary components, an empty backbone counting as one, is defined by $2 - 2g - r = b - n$. For a disconnected shadow this differs from the genus of its fatgraph surface.

**Theorem.** A shadow of genus $g \ge 1$ over two backbones has between $2g+1$ and $6(g+1) - 2$ arcs, and one of genus $0$ has between $2$ and $4$ arcs; every intermediate arc count is attained. In particular there are finitely many shadows over two backbones of each genus.

## Expansion

Contracting non-crossing arcs, isolated vertices and stacks does not change the fatgraph genus, so every diagram projects to a shadow. Euler's formula $2 - 2g = v - e + r$ for the fatgraph bounds the number of arcs linearly in $g$, because every boundary component of a shadow (other than those through the backbone ends) has length at least three. The two-backbone bounds follow by gluing the backbones with $\alpha$, which raises the genus by at most one. Here $\alpha$ joins the $3'$ end of $R$ to the $5'$ end of $S$.

## Sources

- Jørgen E. Andersen, Fenix W.D. Huang, Robert C. Penner, Christian M. Reidys, "Topology of RNA-RNA Interaction Structures", Journal of Computational Biology 19 (2012), 928–943, <https://doi.org/10.1089/cmb.2011.0308>. Published version of arXiv:1112.6194, cited next; locators there refer to the arXiv version.
- Jørgen E. Andersen, Fenix W. D. Huang, Robert C. Penner, Christian M. Reidys, "Topology of RNA-RNA interaction structures", arXiv (2011). Corollary 1. <https://doi.org/10.48550/arXiv.1112.6194>
