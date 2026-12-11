# Adaptive Partition

The partition of `Y` by the value of `binIndex g b`: `y` and `z` share a
block exactly when `binIndex g b y = binIndex g b z`. It is defined for every
`g` and `b`. When `g` is a probability vector and `1 ≤ b`, `binIndex g b y`
is the index of the source's bin containing `y` (`binIndex_spec`), so the
blocks are the nonempty bins `B_[0, t_1], B_(t_1, t_2], …, B_(t_{b-1}, t_b]`
of the adaptive partition `V_b(g)` of Definition 2.
