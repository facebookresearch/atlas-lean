# MST count as a product over weight levels

This page asks how to count the minimum spanning trees of an edge-weighted graph when ties in weight make many trees equally optimal. The method splits the edges into weight levels in the way that Kruskal's algorithm processes them.

**Setting.** Let $G=(V,E)$ be a connected, undirected, simple graph with $n=|V|$ vertices and edge weights $w:E\to\mathbb R$. In phylogenetic and epidemiological typing, the vertices are isolates and $w$ is an allelic distance. A minimum spanning tree (MST) of $G$ is a subgraph that is a tree, contains all vertices of $G$, and has minimum total edge weight among all such subgraphs. Let $\tau_G$ be the number of MSTs of $G$.

Process the edges in increasing weight as in Kruskal's algorithm. At each distinct weight $c$, let $H$ be the graph whose vertices are the components of the forest built from edges of weight $<c$, with all edges of weight $c$ added. Each such edge joins the vertices of $H$ that contain its ends, so $H$ can have parallel edges, and all edges of $H$ have the same weight $c$. For a connected component $C$ of $H$, let $\tau_C$ be the number of spanning trees of $C$, with parallel edges counted as distinct.

**Lemma.** $\tau_G=\prod_C\tau_C$ over the connected components $C$ of these graphs $H$ across all weight levels.

## Depends on

None.

## Proof depends on

None.

## Expansion

Two MSTs can differ only by exchanging edges of equal weight, and an edge of weight $c$ can only be exchanged with another edge of weight $c$ that closes a cycle in $H$; so the choices at different weight levels and in different components are independent, and multiplicativity follows.

## Sources

- Teixeira AS, Monteiro PT, Carriço JA, Ramirez M, Francisco AP, "Not seeing the forest for the trees: size of the minimum spanning trees (MSTs) forest and branch significance in MST-based phylogenetic analysis", PLoS One 2015 Mar 23;10(3):e0119315, Lemma 1, <https://doi.org/10.1371/journal.pone.0119315>, PMCID PMC4370493.
