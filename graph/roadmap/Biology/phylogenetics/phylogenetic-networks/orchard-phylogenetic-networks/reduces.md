# Reduces

`M` is obtained from `N` by reducing (picking) the ordered pair of leaves `(x, y)` (van Iersel,
Janssen, Jones and Murakami 2022, Definition 3). If `(x, y)` is a cherry (distinct leaves with a
common parent), delete the leaf `x` with its arcs, its label and its taxon; if `(x, y)` is a
reticulated cherry (distinct leaves such that the parent `p_x` of `x` is a reticulation and `p_x`
and `y` have a common parent `p_y`), delete the arc from `p_y` to `p_x`. Then suppress unlabelled
vertices of indegree 1 and outdegree 1 one at a time (delete the vertex and add an arc from its
parent to its child) until no vertex of `M` has indegree 1 and outdegree 1.
