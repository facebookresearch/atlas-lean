# Bipartite graph with light self-edges

For a digraph $D$ on $V$, the graph $B^\varepsilon$
on $V \oplus V$ has a left copy $x_l$ (`Sum.inl x`) and a right copy $x_r$ (`Sum.inr x`) of every
vertex $x$, and joins $x_l$ to $y_r$ when $D$ has an arc $x \to y$ or $x = y$ (O'Neil and Emrich,
*BMC Genomics* 13 (Suppl 2) (2012) S4, Methods, "Minimum coloring"). It therefore has the edge
$x_l x_r$ for every vertex $x$, and a loop $x \to x$ of $D$ adds no other edge. For finite $V$
with $n$ elements, `Digraph.matchingWeight` gives weight $1$ to the edges $x_l y_r$ with $x \ne y$
and weight $1 / (n + 1)$ to the edges $x_l x_r$.
