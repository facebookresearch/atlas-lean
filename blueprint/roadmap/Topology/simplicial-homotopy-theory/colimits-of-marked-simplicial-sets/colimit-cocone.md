# Colimit Cocone

Let $F$ be a diagram of marked simplicial sets indexed by a category $J$, and let $c$ be a cocone over the underlying diagram of
simplicial sets, with apex $C$ and legs $c_j \colon F(j) \to C$. Marking on $C$ exactly the degenerate edges and the edges $c_j(b)$,
for $j$ an object of $J$ and $b$ a marked edge of $F(j)$, makes each leg $c_j$ a morphism of marked simplicial sets, and these legs
form a cocone over $F$.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.colimitCocone`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Colimits.lean#L33).
