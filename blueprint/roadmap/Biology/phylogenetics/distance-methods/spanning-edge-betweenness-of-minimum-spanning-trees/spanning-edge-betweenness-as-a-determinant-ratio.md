# Spanning edge betweenness as a determinant ratio

This page asks how the spanning edge betweenness of an edge in a weighted graph can be computed exactly with linear algebra, from the Laplacian matrices of the equal-weight graphs that Kruskal's algorithm forms. Spanning edge betweenness is the fraction of minimum spanning trees that contain the edge.

**Setting.** Let $G=(V,E)$ be a connected, undirected, simple graph with $n=|V|$ vertices and edge weights $w:E\to\mathbb R$. In phylogenetic and epidemiological typing, the vertices are isolates and $w$ is an allelic distance. A minimum spanning tree (MST) of $G$ is a subgraph that is a tree, contains all vertices of $G$, and has minimum total edge weight. Let $\tau_G$ be the number of MSTs of $G$, and let $\tau_G(e)$ be the number of MSTs that contain an edge $e$. The *spanning edge betweenness* of $e$ is

$$\delta_G(e)=\frac{\tau_G(e)}{\tau_G}\in[0,1],$$

the fraction of equally optimal MSTs in which $e$ appears.

Process the edges in increasing weight as in Kruskal's algorithm. At each distinct weight $c$, let $H$ be the graph whose vertices are the components of the forest built from edges of weight $<c$, with all edges of weight $c$ added. Each such edge joins the vertices of $H$ that contain its ends, so $H$ can have parallel edges. An edge of weight $c$ whose two ends lie in the same component of the forest becomes a loop of $H$. Let $C$ be the connected component of $H$ that contains an edge $e$ of weight $c$.

The *contracted Laplacian* $L^C$ of $C$ is the Laplacian of $C$ as a multigraph. Its off-diagonal entry for two vertices is minus the number of edges between them. Its diagonal entry is the degree of the vertex, with loops excluded. For vertices $i$ and $j$ of $C$, let $L^C_{(i)}$ be the matrix $L^C$ with row and column $i$ deleted, and let $L^C_{(ij)}$ be the matrix $L^C$ with rows and columns $i$ and $j$ deleted.

**Theorem.** For every edge $e$ of weight $c$ that joins two different vertices $i$ and $j$ of its component $C$ of $H$, $\delta_G(e)=\det L^C_{(ij)}/\det L^C_{(i)}$. Hence every $\delta_G(e)$ is a ratio of two determinants of contracted Laplacians.

## Depends on

None.

## Proof depends on

- [Spanning edge betweenness in a level component](spanning-edge-betweenness-in-a-level-component.md)
- [Number of spanning trees containing an edge](number-of-spanning-trees-containing-an-edge.md)
- [Matrix-tree theorem for principal minors of the Laplacian](../../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/kirchhoff-matrix-tree-lap-matrix.md)

## Sources

- Teixeira AS, Monteiro PT, Carriço JA, Ramirez M, Francisco AP, "Not seeing the forest for the trees: size of the minimum spanning trees (MSTs) forest and branch significance in MST-based phylogenetic analysis", PLoS One 2015 Mar 23;10(3):e0119315, Section Weighted graphs (algorithm SEB and Lemma 2) with Theorems 1-2 and their multigraph remark in Section Unweighted graphs, <https://doi.org/10.1371/journal.pone.0119315>, PMCID PMC4370493.
