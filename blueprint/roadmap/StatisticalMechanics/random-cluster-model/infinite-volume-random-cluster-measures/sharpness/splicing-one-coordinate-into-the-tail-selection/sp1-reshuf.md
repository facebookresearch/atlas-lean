# Sp1 reshuf

The reshuffle `(B, W) ↦ (c, (B', W))`: it splits the tail labels `B` (coordinates of index at
 least `t`) by `sp1_tailDisint` into their value `c` at coordinate `t` and their part `B'` on the
 coordinates of index at least `t + 1`, leaving the second label vector `W` unchanged.
