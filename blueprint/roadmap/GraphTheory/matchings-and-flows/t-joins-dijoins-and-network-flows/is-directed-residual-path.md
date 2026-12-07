# Is Directed Residual Path

Directed residual `s`-`t` path: simple vertex sequence `vv` of length `n` from `s`
to `t` with a recorded forward/backward choice `dir` at each step. `dir i = true`
selects the forward arc `(vv i, vv (i + 1))` with spare capacity; `dir i = false`
selects the backward arc `(vv (i + 1), vv i)` carrying flow. Vertices are distinct.
