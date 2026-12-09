# Finite subsets detect colorability of the unit-distance plane

Work in classical set theory and fix a positive integer $k$. There is a function from the Euclidean plane to $\{1,\ldots,k\}$ giving different colors to points at distance one if and only if every finite subset $S\subseteq\mathbb R^2$ has a coloring of $S$ with that palette, imposing the condition on all unit-distance pairs in $S$. Equivalently, if no such coloring of the plane exists, some finite set with all its unit-distance edges is not $k$-colorable. Colors may be unused, and the colorings need not be measurable.

## Depends on

- Euclidean distance, proper vertex coloring, and the graph induced by a subset of vertices.

## Proof depends on

- [Finite topological spaces are compact](../../../../../Topology/compactness/finite-topological-space-compact.md): use the discrete topology on the palette.
- [Tychonoff's theorem](../../../../../Topology/compactness/tychonoff-theorem.md): the space of all assignments on $\mathbb R^2$ with that palette is compact in the product topology.

A coloring of the whole plane restricts to each finite subset. In the other direction, for each pair of points at distance one, require that their two coordinates in an assignment differ. This is a closed condition in the product of finite discrete spaces: the two-coordinate projection is continuous and the unequal pairs form a closed subset of the squared palette. Any finite list of conditions involves only finitely many endpoints, so a coloring of that finite induced graph satisfies all of them. Extend it to an assignment on all other points using any fixed color, which exists because $k>0$. The closed conditions have the finite intersection property, so compactness gives one assignment satisfying all of them. This is the unit-distance specialization of graph-coloring compactness.

## Sources

- N. G. de Bruijn and P. Erdős, [*A colour problem for infinite graphs and a problem in the theory of relations*](https://pure.tue.nl/ws/files/4237754/597497.pdf), *Proceedings of the Koninklijke Nederlandse Akademie van Wetenschappen*, Series A 54 (1951), 371–373, graph-coloring result.
- R. Cowen, S. H. Hechler, and P. Mihók, [*Graph Coloring Compactness Theorems Equivalent to BPI*](https://www.jams.or.jp/scm/contents/Vol-6-2/6-14.pdf), §1 for the ordinary graph-coloring theorem and §3, Theorem 3.3, for a generalization. The proof above uses product compactness.
- J. Chybowska-Sokół, K. Junosza-Szaniawski, and K. Węsek, [*Coloring distance graphs on the plane*](https://doi.org/10.1016/j.disc.2023.113441), *Discrete Mathematics* 346 (2023), 113441, §1, for the application of de Bruijn–Erdős to finite subsets of the unit-distance plane.
