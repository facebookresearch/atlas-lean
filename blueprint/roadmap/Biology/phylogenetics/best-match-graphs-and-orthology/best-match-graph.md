# Best match graph of a leaf-colored tree

Let $T$ be a planted phylogenetic (gene) tree with leaf set $L(T)$ and let $\sigma : L(T) \to S$ be a surjective coloring that assigns each gene the species in which it resides; $(T, \sigma)$ is a *leaf-colored tree*. Write $u \preceq_T v$ if $v$ lies on the path from the root to $u$, and $\mathrm{lca}_T$ for the last common ancestor.

A leaf $y$ is a **best match** of the leaf $x$ (Def. 1) if $\sigma(x) \neq \sigma(y)$ and

$$\mathrm{lca}_T(x, y) \preceq_T \mathrm{lca}_T(x, y') \quad \text{for every leaf } y' \text{ with } \sigma(y') = \sigma(y).$$

The **best match graph** (BMG) $\vec G(T, \sigma)$ is the vertex-colored digraph on $L(T)$ with an arc $(x, y)$ exactly when $y$ is a best match of $x$.

## Expansion

If $x$ and $y$ are orthologs, their last common ancestor is a speciation. A gene $y'$ of species $\sigma(y)$ closer to $x$ would sit in the subtree of $x$, and the two subtrees below the speciation would then share the color $\sigma(y)$, which forces a duplication. Hence $y$ is a best match of $x$ and vice versa. Best matches are neither unique nor transitive, in contrast to the clusters-of-orthologous-groups picture.

See also:

- [Orthology is contained in the reciprocal best match graph](reciprocal-best-matches-and-orthology/orthology-is-contained-in-the-reciprocal-best-match-graph.md), for reciprocal best matches, the orthology graph and their inclusion
- [Explains](informative-triple-characterization-of-best-match-graphs/explains.md)
- [Is Best Match Graph](informative-triple-characterization-of-best-match-graphs/is-best-match-graph.md)

## Sources

- D. Schaller, M. Geiß, P. F. Stadler, et al., *Complete characterization of incorrect orthology assignments in best match graphs*, J. Math. Biol. (2021). <https://doi.org/10.1007/s00285-021-01564-8> (PMCID: PMC7894253)
