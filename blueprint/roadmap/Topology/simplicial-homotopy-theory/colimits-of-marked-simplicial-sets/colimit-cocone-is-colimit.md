# Colimit Cocone Is Colimit

If the cocone $c$ over the underlying diagram of simplicial sets is a colimit cocone, then $C$ with the image-generated marking,
together with the legs $c_j$, is a colimit cocone of $F$ in marked simplicial sets. The map to the apex of another marked cocone is
the map of simplicial sets that $c$ gives, and it sends marked edges to marked edges.

Here $F$ is a diagram of marked simplicial sets indexed by a category $J$, and $c$ is a cocone over the underlying diagram of simplicial sets, with apex $C$ and legs $c_j \colon F(j) \to C$. The image-generated marking of $C$ marks an edge of $C$ exactly when it is degenerate or equals $c_j(b)$ for some $j$ and some marked edge $b$ of $F(j)$.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.colimitCoconeIsColimit`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Colimits.lean#L49).
