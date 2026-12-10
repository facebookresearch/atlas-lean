# To Max

Let $(X, E)$ be a marked simplicial set and $Y$ a simplicial set. Every map of simplicial sets $f \colon X \to Y$ is a morphism of
marked simplicial sets $(X, E) \to Y^\sharp$ into the maximal marking of $Y$, in which every edge is marked.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.toMax`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L90).
