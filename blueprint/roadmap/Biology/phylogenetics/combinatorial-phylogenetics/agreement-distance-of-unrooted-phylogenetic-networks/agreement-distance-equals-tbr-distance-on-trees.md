# Agreement distance equals TBR-distance on trees

This page compares two ways to measure how far apart two unrooted binary phylogenetic trees are. The first is the agreement distance, which is defined for networks through maximum agreement graphs. The second is the classical TBR-distance, which counts tree bisection and reconnection moves.

**Networks and trees.** Let $X=\{1,\dots,n\}$. An unrooted binary phylogenetic network $N$ on $X$ is a connected undirected multigraph whose leaves are bijectively labelled by $X$ and whose non-leaf vertices have degree three; it is *proper* if every cut-edge separates two labelled leaves. Let $\mathcal U_n$ be the set of proper such networks. An *unrooted binary phylogenetic tree* on $X$ is such a network that is a tree. $N$ is in *tier* $r$ if $r=|E|-(|V|-1)$, its cyclomatic number, where $V$ and $E$ are the vertex and edge sets of $N$. A *sprout* of a graph is an unlabelled vertex of degree one.

**TBR-distance.** A tree bisection and reconnection (TBR) operation on an unrooted binary phylogenetic tree removes an edge and then reconnects the two resulting smaller trees by a new edge. The *TBR-distance* of two such trees $T,T'$ on $X$ is the minimum number of TBR operations that transform $T$ into $T'$.

**Agreement embeddings.** A graph $G$ with $n$ vertices labelled bijectively by $X$ has an *agreement embedding* into $N$ if subdivisions of its components embed into pairwise edge-disjoint subgraphs of $N$ such that (i) the embedded components cover every edge of $N$, (ii) at most two vertices of $G$ map to the same vertex of $N$, and if two do, one is a sprout and the other a labelled isolated vertex, and (iii) each labelled vertex of $N$ is the image of the vertex of $G$ with the same label.

**Agreement graph.** Let $N,N'\in\mathcal U_n$ be in tiers $r\le r'$ and $l=r'-r$. A graph $G$ with components $S_1,\dots,S_m$ (no sprouts) and $E_1,\dots,E_k$ (each a single edge on two unlabelled vertices) is an *agreement graph* of $N$ and $N'$ if $G$ minus $E_{k-l+1},\dots,E_k$ has an agreement embedding into $N$ and $G$ has an agreement embedding into $N'$. The $S_i$ are *agreement subgraphs*, the $E_j$ *disagreement edges*. A *maximum agreement graph* (MAG) has the fewest disagreement edges, and the *agreement distance* is

$$d_{\mathrm{AD}}(N,N')=k,$$

the number of disagreement edges of a MAG (equivalently, half its number of sprouts). For two trees a MAG is a maximum agreement forest together with its connecting disagreement edges.

**Theorem.** On unrooted binary phylogenetic trees, $d_{\mathrm{AD}}$ equals the TBR-distance.

## Expansion

On trees each agreement subgraph is a tree, so a MAG is a maximum agreement forest, whose number of components minus one is the TBR-distance by the Allen–Steel theorem.

## Sources

- J. Klawitter, "The agreement distance of unrooted phylogenetic networks", Discrete Mathematics & Theoretical Computer Science 22(1) (2020); arXiv:1908.08183, <https://doi.org/10.48550/arXiv.1908.08183>. Section 3, Proposition 3.3.
