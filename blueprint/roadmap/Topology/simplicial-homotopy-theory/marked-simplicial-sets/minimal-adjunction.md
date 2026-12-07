# Minimal Adjunction

The minimal-marking functor $X \mapsto X^\flat$ is left adjoint to the forgetful functor from marked simplicial sets to simplicial
sets. The bijection of hom-sets sends a morphism $X^\flat \to (Y, E)$ to its underlying map $X \to Y$.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.minimalAdjunction`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L125).
