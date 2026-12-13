# The clique

The matrix on `Fin n` whose entry at $(i, j)$ is $0$ for $i = j$ and
$1 / (n - 1)$ otherwise. For $n = 1$ it is the zero matrix. For $n \ge 2$ it is the row-stochastic
weight matrix of the complete graph $K_n$, unweighted: each vertex places an offspring on each of
the other $n - 1$ vertices with weight $1 / (n - 1)$.

## Sources

- introduced here, for the clique $K_n$ of T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 6, with the weights $w_{ij} = 1 / \deg i$ of an unweighted graph (Section 2), which is stated there for $n \ge 2$ vertices.
