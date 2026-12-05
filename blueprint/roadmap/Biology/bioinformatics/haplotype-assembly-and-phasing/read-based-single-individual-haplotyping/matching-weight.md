# Weight of a matching of $B^\varepsilon$

For a digraph $D$ on a finite set $V$ of $n$
vertices, the weight of a subgraph $M$ of $B^\varepsilon$ (`Digraph.doubleCoverWithSelfEdges`) is
the sum over its edges $x_l y_r$ of $1$ when $x \ne y$ and of $1 / (n + 1)$ when $x = y$ (O'Neil
and Emrich, *BMC Genomics* 13 (Suppl 2) (2012) S4, Methods, "Minimum coloring").
