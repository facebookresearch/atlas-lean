# Iteration Cost

The charge for processing node `i` in state `(x, W)`. Both branches charge
the emptiness test, removal of `i` and `constraint i x`. If `f x i = x i`,
the successor keeps `x` and erases `i`, with no further charge. Otherwise it updates
`x i` to `f x i` and unions `dep i` into `W.erase i`, also charging `enumerate i`
and one `add j` for each `j ∈ dep i`, even if `j` is already queued.
This definition does not require `i ∈ W`.
