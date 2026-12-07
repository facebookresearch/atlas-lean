# Min

For a simplicial set $X$, the minimal marking $X^\flat$ is the marked simplicial set $(X, s_0(X_0))$ whose marked edges are exactly
the degenerate edges $s_0(v)$ of $X$, for $v$ a vertex.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- J. Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170, Princeton University Press, 2009 (revised version of April 9, 2017), §3.1, the paragraph after Definition 3.1.0.1.
- [`SSet.Marked.min`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L71).
