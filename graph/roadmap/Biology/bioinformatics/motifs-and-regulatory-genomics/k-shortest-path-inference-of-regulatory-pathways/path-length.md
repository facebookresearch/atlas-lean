# Length of a path in the k-shortest-paths model

Let $d$ be a real length on ordered pairs
of vertices. The length of a path given as a list of vertices $v_0, \dots, v_m$ is the sum
$\sum_{i < m} d(v_i, v_{i+1})$ of the lengths of its consecutive pairs of vertices; a list with at
most one vertex has length $0$.

## Sources

- Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, where the distance of a path followed by an edge is the sum of their distances.
