# The suppressor graphs $H_{a,k}$ of Goldberg, Lapinskas and Richerby

For integers $a, k \ge 1$, the graph $H_{a,k}$ is the finite simple undirected graph whose vertex set is the disjoint union
of four sets $V_0, V_1, V_2, V_3$ with

$$|V_0| = ak, \qquad |V_1| = a^2k^2, \qquad |V_2| = a^2k, \qquad |V_3| = a^2k,$$

and whose edges are those of

- the complete bipartite graph between $V_0$ and $V_1$;
- $a^2k$ vertex-disjoint stars with $k$ leaves each between $V_1$ and $V_2$: each vertex of $V_2$ is the centre of one
  star, and the leaves of the stars are the vertices of $V_1$, each a leaf of exactly one star;
- a perfect matching between $V_2$ and $V_3$.

So $H_{a,k}$ has $ak + a^2k^2 + 2a^2k$ vertices. A vertex of $V_0$ has degree $a^2k^2$, a vertex of $V_1$ has
degree $ak + 1$, a vertex of $V_2$ has degree $k + 1$ and a vertex of $V_3$ has degree $1$. The graph is connected.

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", *Random Structures & Algorithms* 56 (2020), 597–647, doi:10.1002/rsa.20890 (checked with Crossref); read as arXiv:1804.02293v4, <https://arxiv.org/abs/1804.02293v4>: Section 8, the definition of $H_{a,k}$ and Figure 2.
