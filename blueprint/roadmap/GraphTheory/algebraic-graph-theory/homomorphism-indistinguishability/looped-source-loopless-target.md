# A graph with a loop has no homomorphism to a simple graph

Let $K$ be a finite undirected graph without parallel edges. If $K$ has a loop and $G$ is a finite simple graph, then $\hom(K,G)=0$.

## Proof sketch

A loop at $v$ means $v\sim_K v$. A homomorphism $f:K\to G$ would therefore require $f(v)\sim_G f(v)$, but no vertex of $G$ is adjacent to itself.

## Depends on

- [Graph homomorphism count](graph-homomorphism-count.md)
- [Finite simple graph](../../planar-graphs-and-minors/graph-minors/fin-graph.md)

## Sources

- L. Mančinska and D. E. Roberson, “Quantum isomorphism is equivalent to equality of homomorphism counts from planar graphs,” [FOCS 2020, pp. 661–672](https://doi.org/10.1109/FOCS46700.2020.00067). See [arXiv:1910.06958v2](https://arxiv.org/abs/1910.06958v2), §2.1, Definition 2.1 and the observation immediately following it that a vertex with a loop can only map to a vertex with a loop.
