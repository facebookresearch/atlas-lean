# Edge stretch and low-stretch spanning trees

In a finite connected simple graph with
strictly positive edge lengths, stretch is one plus the weighted length of the unique tree
path divided by the edge length. The formula holds for either ordering of the endpoints and
every tree path between them. Stretch is at least one, and is two on tree edges.

For strictly positive weights and a factor at least one, low stretch means that the weighted
stretch sum is bounded by the factor times the ℓ¹ norm of the weights, expressed as the sum
of their absolute values. Unit weights give total stretch at most the factor times the number
of edges, and average stretch at most the factor when the edge set is nonempty. Finiteness is
the standard finite-graph setting for these sums; undirected edges are counted once.

## Sources

- Alon, Karp, Peleg and West, *A Graph-Theoretic Game and Its Application to the k-Server Problem*, SIAM J. Comput. 24(1) (1995); Elkin, Emek, Spielman and Teng, *Lower-Stretch Spanning Trees*, STOC (2005), arXiv:cs/0411064; van den Brand et al., *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*, FOCS (2023), arXiv:2309.16629.
