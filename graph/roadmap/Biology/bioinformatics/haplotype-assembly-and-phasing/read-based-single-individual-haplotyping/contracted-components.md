# Components of a contracted matching

For a digraph $D$ on a finite set $V$ and a subgraph
$M$ of $B^\varepsilon$ (`Digraph.doubleCoverWithSelfEdges`), contracting the two copies $x_l$ and
$x_r$ of each vertex $x$ gives the graph on $V$ that joins $x \ne y$ when $M$ has the edge
$x_l y_r$ or the edge $y_l x_r$, and `Digraph.contractedComponents M` is the family of the vertex
sets of the connected components of that graph (O'Neil and Emrich, *BMC Genomics* 13 (Suppl 2)
(2012) S4, Methods, "Minimum coloring", Theorem 1).
