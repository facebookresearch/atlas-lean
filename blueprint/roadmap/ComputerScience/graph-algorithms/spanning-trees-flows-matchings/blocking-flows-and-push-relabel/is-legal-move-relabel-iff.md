# Relabel criterion

For natural capacities `c`, integer arc entries `f`, and natural
heights `h` on `Fin n`, a relabel at `u` is legal exactly when `f` is a preflow, `h` is valid,
`u` is active, and there is no residual arc from `u` that drops by one in height. All heights
other than `u` are unchanged, and the new height at `u` is one more than the old height of
an attaining neighbor whose height is no greater than that of any outgoing residual neighbor.
In particular, a positive residual loop at `u` includes the old height `h u` in that comparison,
and an empty outgoing residual neighborhood admits no relabel. The move does not change the flow.
