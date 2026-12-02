# De Casteljau

The de Casteljau recurrence for control points in a real vector space: depth `0` gives
`c 0`, and depth `n + 1` is the affine combination
`(1 - t) • deCasteljau t c n + t • deCasteljau t (fun j => c (j + 1)) n`. The point `c^r_i` of
the de Casteljau triangle at `t` is `deCasteljau t (fun j => c (i + j)) r`. Depth `n` uses only
`c 0, ..., c n`. It is defined for every real `t`; each step is a convex combination when
`t ∈ [0,1]`.
