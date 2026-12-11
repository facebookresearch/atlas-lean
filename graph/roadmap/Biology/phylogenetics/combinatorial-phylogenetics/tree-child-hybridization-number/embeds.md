# Embeds

`Embeds N T v E`: the planar tree `T` embeds in `N` with its root at the vertex `v`, using
exactly the arcs in `E`. A leaf `x` embeds at the vertex `labels[x]`, using no arcs. A node
with subtrees `l` and `r` embeds at `v` when `l` embeds at a vertex `a` using `E`, `r` embeds
at a vertex `b` using `F`, and there are directed paths from `v` to `a` and from `v` to `b`,
each with at least one arc and no repeated vertex, such that the arc sets of the two paths,
`E` and `F` are pairwise disjoint; the node then uses the arcs of both paths together with `E`
and `F`. So the paths of different edges of `T` share no arc, also across different subtrees.
This is a recursive form of the embeddings of Section 2.2 of the source.
