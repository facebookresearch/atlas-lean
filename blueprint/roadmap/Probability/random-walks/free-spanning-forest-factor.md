# A universal factor of IID for the free uniform spanning forest, as a statement

Code a simple graph on $\mathbb N$ by its symmetric Boolean adjacency matrix with false diagonal, and code each possible edge once by its sorted pair of distinct endpoints. This is the statement that there exists one Boolean edge-selection rule $\Phi(G,U,e)$, jointly Borel in graph code, real vertex labels, and edge, that commutes pointwise with all permutations of $\mathbb N$ acting on graphs, labels and edges together. It uses no distinguished vertex. For every connected locally finite such graph and every measurable vertex label family with independent uniform $[0,1]$ finite marginals, the output has the following law.

Take any increasing exhaustion by nonempty finite connected subgraphs of $G$ whose union contains every edge. For any finite sets $A,B$ of possible edges, the proportion of spanning trees in the exhaustion subgraph containing every edge of $A$ and no edge of $B$ converges to the probability that the output contains every edge of $A$ and no edge of $B$. The rule is measurable at every output edge. The input has arbitrary probability-space realization of the prescribed IID labels.

Lyons (2014) records, from earlier work, that for an invariant determinantal process on a sofic group $\Gamma$ given by an equivariant positive contraction, "If $\Gamma$ is amenable and $E = \Gamma$, then $\mathbf{P}^Q$ is isomorphic to a Bernoulli process" (Proc. ICM 2014, Section 5.2, Theorem 5.5). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "The free uniform spanning forest is a factor of IID" (OpenAI Math Release preprint OAI:The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026, September 25, 2026, Theorem 1.1). The source is a preprint; no published version is listed.

**Conventions.** Use standard Borel graph and edge codes, the product vertex-label law, exhaustion of the graph by finite connected subgraphs (not required to be induced), and free spanning-tree cylinder limits. Finite uniform laws do not identify boundary vertices.

## Depends on

- [Free uniform spanning forest factor rule](free-spanning-forests/free-spanning-forest-cylinder-law.md)

## Expansion

The exhaustion-independent free forest law and a graph-uniform Borel sampling construction compatible with all relabellings, not only automorphisms of a particular transitive graph.

Separate existence and uniqueness from cylinder limits, then prove the universal factor construction and its pointwise covariance under relabelling. In the coding bridge include possible nonedges and incompatible finite prescriptions, which must have the same cylinder probabilities as in the finite limits.

## Sources

- [Comparator statement: `OAI.Problem336.fusf_is_factor_iid`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeUniformSpanningForest.lean#L141-L143), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeUniformSpanningForest.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/231.md)
- R. Lyons, "Determinantal probability: basic properties and conjectures", *Proceedings of the International Congress of Mathematicians* (Seoul, 2014): Section 5.2, Theorem 5.5; read in the author's copy of the published version, <https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf>, and in [arXiv:1406.2707](https://arxiv.org/abs/1406.2707).
- OpenAI, "The free uniform spanning forest is a factor of IID", OpenAI Math Release preprint OAI:The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026, September 25, 2026, Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf>. The source is a preprint; no published version is listed.
