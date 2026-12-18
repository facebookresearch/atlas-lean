# Gusfield-Eddhu-Langley polynomial reconstruction of galled trees

When binary sequences admit a galled tree, a phylogenetic network whose recombination cycles are vertex-disjoint, one can be found in polynomial time even with an unknown ancestral sequence, and it uses the minimum number of recombinations over all networks.

Let $M$ be an $n\times m$ binary matrix whose rows are sequences and columns are sites. Two sites are incompatible if all four pairs $00,01,10,11$ occur in their columns; the incompatibility graph has the sites as vertices and incompatible pairs as edges, and a component is nontrivial if it has at least two sites. A phylogenetic network for $M$ with unknown root sequence derives the rows by single mutations per site and recombinations; it is a galled tree if its recombination cycles are vertex-disjoint.

**Theorem (Gusfield, 2005).** Under the hypotheses above, whether $M$ has a root-unknown galled tree can be decided, and one constructed, in time polynomial in $n$ and $m$; if one exists, every phylogenetic network for $M$ has at least as many recombination nodes, and

$$
R_{\min}(M)=\#\{\text{nontrivial connected components of the incompatibility graph of }M\}.
$$

Each gall of the galled tree corresponds to one nontrivial component. The root-known version, with a fixed ancestral sequence and a conflict graph in place of the incompatibility graph, was established earlier by Gusfield, Eddhu and Langley.

## Depends on

- [Perfect phylogeny and the four-gamete condition](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/exists-perfect-phylogeny-iff.md)

## Proof depends on

- [Perfect phylogeny and the four-gamete condition](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/exists-perfect-phylogeny-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Perfect phylogeny, incompatible site pairs and the conflict graph.
2. Structure of galled trees: each gall corresponds to a nontrivial conflict component.
3. Polynomial algorithm and optimality of the recombination count.

## Sources

- [D. Gusfield, *Optimal, efficient reconstruction of root-unknown phylogenetic networks with constrained recombination*, Journal of Computer and System Sciences (2005)](https://doi.org/10.1016/j.jcss.2004.12.009)
