# Top-k shortest simple paths from a source

Let $G$ be a digraph on a finite vertex type,
$d$ a length on ordered pairs of vertices, $s$ a source vertex, $k$ a natural number and $a$ a
vertex. A path is a list of vertices, its length is the sum of $d(u, v)$ over its consecutive
vertices $u, v$, and a simple path from $s$ to $a$ is a list of distinct vertices that starts at
$s$, ends at $a$ and joins consecutive vertices by edges of $G$. The top-$k$ shortest paths to $a$
are the simple paths from $s$ to $a$ that have fewer than $k$ simple paths from $s$ to $a$ of
strictly smaller length.

## Sources

- Y.-K. Shih and S. Parthasarathy, "A single source k-shortest paths algorithm to infer regulatory pathways in a gene network", *Bioinformatics* 28 (2012), i49–i58, §4.2, where the top-$k$ paths are the $k$ shortest ones; the form by strictly shorter paths, which keeps ties, is not the source's.
