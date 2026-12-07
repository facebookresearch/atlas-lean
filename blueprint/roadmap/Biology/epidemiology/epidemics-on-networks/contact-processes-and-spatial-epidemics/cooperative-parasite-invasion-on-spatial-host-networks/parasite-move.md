# Parasite Move

Where the `j`-th parasite released at `x` moves in generation `g`: with `U = U_(N,g,x,j)`
its choice variable in `[0,1]` and `deg` the number of neighbours of `x`, the neighbour
indexed by `min(⌊U·deg⌋, deg - 1)` among the ordered neighbours (`none` when `x` has no
neighbours: the parasite dies without attacking).
