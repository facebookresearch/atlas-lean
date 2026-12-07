# Finite Velocity Bins Summary

The summary of a list of velocity bins `(v_a, w_a)` with real weights. With
`W = ∑ w_a` the total weight, the summary is `none`, with no mean, exactly when `W = 0`.
Otherwise it is `some (W, u, S)`, with the weighted mean `u = (∑ w_a v_a) / W` and the
unnormalized centered second moment `S i j = ∑ w_a (v_a i - u i) (v_a j - u j)`, not divided
by `W`.
