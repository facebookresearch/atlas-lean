# Above

The index `above n x = ⌊(x - a) / δ⌋₊ + 1`. For `a ≤ x < b` it is the index of the first grid
point strictly above `x` (`floor_succ_spec`). Outside that range it need not be: below `a` the
first point above `x` has index `0`, and for `x ≥ b` the index exceeds `n + 1`.
