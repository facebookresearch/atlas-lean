# Simple path from a source in the k-shortest-paths model

Let $G$ be a digraph and $s, a$
vertices. A list of vertices is a simple path from $s$ to $a$ in $G$ when it is a chain from $s$
to $a$ in the adjacency relation of $G$ (a nonempty list that starts at $s$, ends at $a$ and joins
consecutive vertices by edges of $G$, CSLib's `List.IsChainFromTo`) and repeats no vertex.

## Sources

- Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, where the top-$k$ shortest paths are simple paths, in which no node appears twice.
