# Arc followed by a gap

For arcs of length `a` with starting points `x : ι → ℝ` on the circle
`[0, 1)` (taken modulo `1`) and a finite set `P` of present arcs, arc `i` is followed by a gap when
no present arc starts in the window `(x i, x i + a]` modulo `1`: `Int.fract (x j - x i)` is not
in `(0, a]` for any `j ∈ P`; for `j = i` it is `0`, so arc `i` itself never counts. For
`0 < a < 1` this means that the points just past the end `x i + a` of arc `i` lie on no present
arc (`isGapAfter_iff`).
