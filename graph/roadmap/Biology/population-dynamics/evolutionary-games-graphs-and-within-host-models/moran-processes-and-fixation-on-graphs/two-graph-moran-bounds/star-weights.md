# The star

The matrix on `Fin n`, for $n \ge 1$, whose entry at $(i, j)$ is $0$ for
$i = j$, $1 / (n - 1)$ for $i = 0$ and $j \ne 0$, $1$ for $i \ne 0$ and $j = 0$, and $0$
otherwise. For $n = 1$ it is the zero matrix. For $n \ge 2$ it is the row-stochastic weight matrix
of the undirected, unweighted star with center $0$: each vertex places an offspring on each of its
neighbours with weight $1 / \deg$, so the center places one on each of the $n - 1$ leaves with
weight $1 / (n - 1)$, and a leaf places one on the center.

## Sources

- introduced here, for the star $S_n$ of T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, with the weights $w_{ij} = 1 / \deg i$ of an unweighted graph (Section 2), which is stated there for $n \ge 2$ vertices.
