# Convex-hull property

For `t ∈ [0,1]`, the point at `t` of the Bézier curve of degree
`n` lies in the convex hull of its control points `c 0, ..., c n`. This theorem does not cover
`t` outside `[0,1]`; there, for `n ≥ 1`, some Bernstein weights are negative and the property
can fail (for example `n = 1`, `c 0 = 0`, `c 1 = 1` in `ℝ`, `t = 2` gives the point `2`).
