# Push criterion

For natural capacities `c`, integer arc entries `f`, and natural
heights `h` on `Fin n`, a push is legal exactly when `f` is a preflow, `h` is valid, its
origin `u` is active, its combined residual capacity `r` to `v` is positive, and the height
drops by one. The amount `d` is the smaller of the net inflow at `u` and `r`, and the
saturation flag is true exactly when `d = r`. The resulting arc matrix cancels `min d (f v u)`
on the reverse entry, adds the remainder on the forward entry, and leaves every other entry
unchanged. The move does not change the heights.
