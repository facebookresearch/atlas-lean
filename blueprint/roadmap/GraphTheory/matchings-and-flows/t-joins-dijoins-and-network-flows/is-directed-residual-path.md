# Is Directed Residual Path

Directed residual `s`-`t` path: a vertex sequence `vv` of positive length `n` with `vv 0 = s`
and `vv n = t`, and a recorded forward/backward choice `dir` at each step `i < n`. `dir i = true`
selects the forward arc `(vv i, vv (i + 1))` with spare capacity,
`f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))`; `dir i = false` selects the backward arc
`(vv (i + 1), vv i)` carrying flow, `0 < f (vv (i + 1)) (vv i)`. The vertices `vv 0, …, vv n` are
distinct.
