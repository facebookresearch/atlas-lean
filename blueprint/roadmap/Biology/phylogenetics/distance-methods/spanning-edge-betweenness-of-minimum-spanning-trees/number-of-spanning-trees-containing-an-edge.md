# Number of spanning trees containing an edge

This page asks how many spanning trees of a connected graph pass through one given edge, and how to read that number from the Laplacian matrix of the graph. This count is one step in computing spanning edge betweenness.

**Setting.** Let $G=(V,E)$ be a connected, undirected, simple graph with $n=|V|$ vertices. A spanning tree of $G$ is a subgraph of $G$ that is a tree and contains all vertices of $G$. Let $L$ be the (unweighted) Laplacian of $G$. This is the $n\times n$ matrix whose diagonal entry $L_{uu}$ is the degree of $u$, and whose off-diagonal entry $L_{uv}$ is $-1$ when $(u,v)\in E$ and $0$ otherwise. Let $L_{(i)}$ be the matrix $L$ with row and column $i$ deleted, and let $L_{(ij)}$ be the matrix $L$ with rows and columns $i$ and $j$ deleted. By the [matrix-tree theorem](../../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/kirchhoff-matrix-tree-lap-matrix.md), $\det L_{(i)}$ is the number of spanning trees of $G$ for every $i$.

**Theorem.** For $e=(i,j)\in E$, $\det L_{(ij)}$ equals the number of spanning trees of $G$ that contain $e$.

## Depends on

None.

## Proof depends on

- [Matrix-tree theorem for principal minors of the Laplacian](../../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/kirchhoff-matrix-tree-lap-matrix.md)

## Expansion

Deleting $e$ gives $G'$ with Laplacian $L'$, and the spanning trees containing $e$ number $\det L_{(i)}-\det L'_{(i)}$. Since $L_{(i)}$ and $L'_{(i)}$ differ only in the $(j,j)$ entry, by exactly $1$, cofactor expansion along row $j$ gives $\det L_{(i)}=\det L'_{(i)}+\det L_{(ij)}$.

## Sources

- Teixeira AS, Monteiro PT, Carriço JA, Ramirez M, Francisco AP, "Not seeing the forest for the trees: size of the minimum spanning trees (MSTs) forest and branch significance in MST-based phylogenetic analysis", PLoS One 2015 Mar 23;10(3):e0119315, Theorem 2, <https://doi.org/10.1371/journal.pone.0119315>, PMCID PMC4370493.
