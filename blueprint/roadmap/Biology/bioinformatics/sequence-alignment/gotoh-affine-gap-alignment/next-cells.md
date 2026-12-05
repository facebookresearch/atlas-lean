# Next Cells

The row for `a :: xs`, computed from the row for `xs`. For a second suffix `b :: ys`, let
`D` be the no-gap score at `(xs, ys)` plus `σ a b`, `X` the gap-in-second score at
`(xs, b :: ys)`, and `Y` the gap-in-first score at `(a :: xs, ys)`. The new cell is
`allowStop (max D (max (X + o) (Y + o)), max D (max (X + e) (Y + o)),
max D (max (X + o) (Y + e)))`. At the empty second suffix, with `X` from `(xs, [])`, the
cell is `allowStop (X + o, X + e, X + o)`. Missing cells in the supplied row default to zero.
