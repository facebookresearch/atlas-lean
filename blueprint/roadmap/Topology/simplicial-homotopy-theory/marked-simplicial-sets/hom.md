# Hom

A morphism $(X, E) \to (Y, E')$ of marked simplicial sets is a map of simplicial sets $f \colon X \to Y$ that sends every marked
edge of $X$ to a marked edge of $Y$, that is, $f(E) \subseteq E'$. Two morphisms are equal when their underlying maps of simplicial
sets are; with identities and composition of the underlying maps, marked simplicial sets form a category.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- J. Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170, Princeton University Press, 2009 (revised version of April 9, 2017), Definition 3.1.0.1.
- [`SSet.Marked.Hom`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L42).
