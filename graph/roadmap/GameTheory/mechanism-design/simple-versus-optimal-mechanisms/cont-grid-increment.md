# Cont Grid Increment

The increment `R(v_k) - R(v_{k+1})` at grid index `k`, with `v_k = contGridPrice γ n k`, and
`R(v_L) - 0` at the last index `L = contGridLast n`, where the top cell ends at infinity. For
`γ ≥ 1` these are the positive potential increments of Definition 1 (`contGridIncrement_pos`).
