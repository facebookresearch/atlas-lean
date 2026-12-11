# To Pair

Read a two-mode tuple GSVD back as the row, first-column and second-column GSVDs of
`A` and `B`, by the inverse relabelings of `Pair.toMultiPair`: `row` is `g.row` with columns
$(x,y)$ read as the tuple $p$ with $p_0=x$, $p_1=y$, and `x`, `y` come from `g.col 0` and
`g.col 1`. In particular existence of a `MultiPair` supplies an actual third-order `Pair`.
