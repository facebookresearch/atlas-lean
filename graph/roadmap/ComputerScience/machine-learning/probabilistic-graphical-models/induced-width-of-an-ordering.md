# Induced width of an ordering

Let $H$ be a finite undirected graph and $d$ an ordering of its vertices. The induced graph $H_d$ is
obtained by processing the vertices from last to first and, when processing $v$, adding edges between
all pairs of distinct neighbours of $v$ that precede $v$ in $d$ (the neighbours in the current graph, including
earlier fill edges); no edge is removed. The induced width $w^*(d)$ is the maximum, over vertices $v$, of the number of
neighbours of $v$ in $H_d$ that precede $v$ (zero for a graph with no edges).

## Remarks

The source's claims beyond the statement above.

For a nonempty graph, minimising the induced width over vertex orders gives the tree-width when the width of a decomposition is its largest bag size minus one. Using the largest bag size instead increases the value by one (Sections 2.1, p. 46, and 4.2, p. 60).

## Related topics

- [Tree-width](../../../GraphTheory/planar-graphs-and-minors/tree-width/README.md)

## Sources

- R. Dechter, *Bucket elimination: a unifying framework for reasoning*, Artificial Intelligence 113 (1999) 41–85, Section 2: induced graph, induced width $w^*(d)$ and $w^*$ (p. 46). <http://ics.uci.edu/~dechter/publications/r76A.pdf>
