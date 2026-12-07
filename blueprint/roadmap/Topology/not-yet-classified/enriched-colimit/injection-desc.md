# Injection desc

Let $\mathcal C$ be a category enriched in simplicial sets and $K : J \to \mathrm{EnrichedDiagram}(\mathcal C)$ a diagram of enriched functors from $\mathcal C$ to marked simplicial sets such that, for every object $x$, the diagram $j \mapsto K_j(x)$ of marked simplicial sets has a colimit. Let $L$ be the enriched diagram $x \mapsto \operatorname{colim}_j K_j(x)$, with injections $\iota_j : K_j \to L$. For every cocone $q$ over $K$ with induced map $d : L \to q_{\mathrm{pt}}$ and every $j \in J$, $\iota_j \gg d = q_j$.

## Sources

- [`SSet.Marked.EnrichedColimit.injection_desc`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/EnrichedColimit.lean#L87).
