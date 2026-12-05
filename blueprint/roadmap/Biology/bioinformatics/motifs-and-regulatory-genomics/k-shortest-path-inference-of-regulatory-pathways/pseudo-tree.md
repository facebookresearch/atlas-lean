# Pseudo tree as a trie of the top-k shortest simple paths

Let $G$ be a digraph on a
finite vertex type, $d$ a length on ordered pairs of vertices, $s$ a source vertex and $k$ a
natural number. The pseudo tree is the trie of all top-$k$ shortest simple paths from $s$ to the
vertices other than $s$: the set of lists of vertices consisting of the root path $[s]$ and every
nonempty prefix of a top-$k$ shortest path from $s$ to a vertex $a \ne s$. Its elements are its
tree nodes, each its own tree-path, and the graph vertex of a tree node is the last vertex of its
tree-path.

## Sources

- Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, Definitions 1 and 2.
