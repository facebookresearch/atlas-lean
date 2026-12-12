# Every ancestral graph has a unique maximal supergraph with the same m-separations

Adding bidirected edges between non-adjacent endpoints of inducing paths turns any ancestral graph into a unique maximal ancestral graph with the same m-separations, in which non-adjacent pairs are always m-separable.

**Theorem (maximal ancestral graphs).** Let $G$ be an ancestral graph on a finite vertex set: a mixed graph with directed, bidirected and undirected edges that has no directed cycle, no almost directed cycle, and no arrowhead at an endpoint of an undirected edge. Call $G$ *maximal* if every pair of non-adjacent vertices is m-separated by some set. An *inducing path* between $a$ and $b$ is a path on which every non-endpoint vertex is a collider and an ancestor of $a$ or of $b$. Then there is a unique maximal ancestral graph $\bar G\supseteq G$, obtained by adding a bidirected edge $a\leftrightarrow b$ for each non-adjacent pair $a,b$ joined by an inducing path in $G$; $\bar G$ has the same vertices, the same ancestral relations and the same m-separation relation as $G$. Moreover $G$ is maximal if and only if it has no inducing path between non-adjacent vertices.

## Expansion

An inducing path between $a$ and $b$ is m-connecting given any set not containing $a$ or $b$, so non-adjacent endpoints of inducing paths are exactly the pairs that cannot be m-separated; adding $a\leftrightarrow b$ for them removes no separation, and one checks that the added edges create no directed or almost directed cycle and no arrowhead into an undirected edge. Uniqueness follows because the added edges are determined by the separation relation. A good expansion adds pages for inducing paths, the m-connection lemma and the ancestrality check for the added edges.

## Depends on

- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)

## Proof depends on

- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)
- [Ancestral graph models are closed under marginalization and conditioning](ancestral-graph-models-closed-under-marginals-and-conditionals.md)

## Sources

- T. Richardson, P. Spirtes, *Ancestral graph Markov models*, The Annals of Statistics 30(4):962-1030, 2002. Section 5 (maximal ancestral graphs and inducing paths). <https://doi.org/10.1214/aos/1031689015>
