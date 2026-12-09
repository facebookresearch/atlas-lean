# To Multi Pair

Reindex all three GSVDs of a third-order pair into `MultiPair`: the row GSVD is `g.row`
with columns relabeled by $p\mapsto(p_0,p_1)$, and the GSVDs of modes 0 and 1 are `g.x` and
`g.y` with rows relabeled by $(k,r)\mapsto(k,r_1)$ and $(k,r)\mapsto(k,r_0)$. Frames, weights
and right factors keep their entries under these relabelings.
