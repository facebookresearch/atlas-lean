# Mader's degree bound for a highly connected subgraph

Write $d(G)$ for the average degree
of a finite simple graph $G$. If $k$ is a positive integer and $d(G)\ge 4k$, there is a subgraph
$H$ of $G$ with vertex connectivity at least $k+1$ and $d(H)>d(G)-2k$.

## Sources

- F. Bonchi, D. García-Soriano, A. Miyauchi and C. E. Tsourakakis, *Finding densest $k$-connected subgraphs*, [§3.1, proof of Theorem 2, equation (1), pp. 38–39](https://www.cs.upc.edu/~dgarcia/pubs/finding-densest-k-connected-subgraphs.pdf#page=5). For unit weights and density threshold $2k$, their proof gives a $(k+1)$-connected $H$ with $|E(H)|>d(G)(|V(H)|-k)/2$ and minimum degree greater than $d(G)/2$. The conclusion in the form $d(H)>d(G)-2k$ is not stated in the source and is proved here.
