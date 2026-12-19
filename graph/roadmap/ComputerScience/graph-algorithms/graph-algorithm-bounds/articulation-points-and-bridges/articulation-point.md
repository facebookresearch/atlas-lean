# Articulation point

Let $G$ be an undirected graph. A vertex $a$ of $G$ is an articulation point of $G$ if there are
vertices $v$ and $w$ such that $v$, $w$ and $a$ are distinct, there is at least one path from $v$
to $w$ in $G$, and every path from $v$ to $w$ in $G$ passes through $a$. Here a path from $v$ to
$w$ means a sequence of vertices and edges of $G$ that leads from $v$ to $w$.

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §1 (paths), p. 146; §3, Definition 3, p. 150.
