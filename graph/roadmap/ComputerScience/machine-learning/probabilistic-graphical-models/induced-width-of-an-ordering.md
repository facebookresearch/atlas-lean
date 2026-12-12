# Induced width of an ordering

Let $H$ be a finite undirected graph and $d$ an ordering of its vertices. The induced graph $H_d$ is
obtained by processing the vertices from last to first and, when processing $v$, adding edges between
all pairs of distinct neighbours of $v$ that precede $v$ in $d$ (the neighbours in the current graph, including
earlier fill edges); no edge is removed. The induced width $w^*(d)$ is the maximum, over vertices $v$, of the number of
neighbours of $v$ in $H_d$ that precede $v$ (zero for a graph with no edges).

## Remarks

The source's claims beyond the statement above.

The source continues: "The induced width of a graph, w∗, is the minimal induced width over all its ordered graphs. Another known related concept is tree-width. The tree-width of a graph is identical to its induced-width plus one." (Section 2.1, p. 46.) It repeats this in Definition 4: "The induced graph suggests a hyper-tree embedding of the original graph whose tree-width equals the induced-width. Thus, the tree-width of a graph is the minimal induced width plus one [2]." (Section 4.2, p. 60.)

## Related topics

- [Tree-width](../../../GraphTheory/planar-graphs-and-minors/tree-width/README.md)

## Sources

- R. Dechter, *Bucket elimination: a unifying framework for reasoning*, Artificial Intelligence 113 (1999) 41–85, Section 2: induced graph, induced width $w^*(d)$ and $w^*$ (p. 46). <http://ics.uci.edu/~dechter/publications/r76A.pdf>
