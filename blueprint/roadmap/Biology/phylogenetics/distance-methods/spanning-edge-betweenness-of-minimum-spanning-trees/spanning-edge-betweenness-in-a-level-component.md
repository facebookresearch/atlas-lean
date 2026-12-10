# Spanning edge betweenness in a level component

This page asks how the spanning edge betweenness of an edge in a weighted graph relates to the same quantity in the equal-weight component that Kruskal's algorithm forms at the weight of the edge. Spanning edge betweenness is the fraction of minimum spanning trees that contain the edge.

**Setting.** Let $G=(V,E)$ be a connected, undirected, simple graph with $n=|V|$ vertices and edge weights $w:E\to\mathbb R$. In phylogenetic and epidemiological typing, the vertices are isolates and $w$ is an allelic distance. A minimum spanning tree (MST) of $G$ is a subgraph that is a tree, contains all vertices of $G$, and has minimum total edge weight. Let $\tau_G$ be the number of MSTs of $G$, and let $\tau_G(e)$ be the number of MSTs that contain an edge $e$. The *spanning edge betweenness* of $e$ is

$$\delta_G(e)=\frac{\tau_G(e)}{\tau_G}\in[0,1],$$

the fraction of equally optimal MSTs in which $e$ appears. It is a support value for $e$ that is analogous to a bootstrap proportion.

Process the edges in increasing weight as in Kruskal's algorithm. At each distinct weight $c$, let $H$ be the graph whose vertices are the components of the forest built from edges of weight $<c$, with all edges of weight $c$ added. Each such edge joins the vertices of $H$ that contain its ends, so $H$ can have parallel edges. For a connected component $C$ of $H$, let $\tau_C$ be the number of spanning trees of $C$, and let $\tau_C(e)$ be the number of spanning trees of $C$ that contain $e$, with parallel edges counted as distinct. The spanning edge betweenness of $e$ in $C$ is $\delta_C(e)=\tau_C(e)/\tau_C$.

**Lemma.** Take $H$ at weight level $c$. Then, for an edge $e$ of weight $c$ lying in component $C$, $\delta_G(e)=\delta_C(e)$.

## Depends on

None.

## Proof depends on

- [MST count as a product over weight levels](mst-count-as-a-product-over-weight-levels.md)

## Expansion

Two MSTs can differ only by exchanging edges of equal weight, and an edge of weight $c$ can only be exchanged with another edge of weight $c$ that closes a cycle in $H$; so the choices at different weight levels and in different components are independent.

## Sources

- Teixeira AS, Monteiro PT, Carriço JA, Ramirez M, Francisco AP, "Not seeing the forest for the trees: size of the minimum spanning trees (MSTs) forest and branch significance in MST-based phylogenetic analysis", PLoS One 2015 Mar 23;10(3):e0119315, Lemma 2, <https://doi.org/10.1371/journal.pone.0119315>, PMCID PMC4370493.
