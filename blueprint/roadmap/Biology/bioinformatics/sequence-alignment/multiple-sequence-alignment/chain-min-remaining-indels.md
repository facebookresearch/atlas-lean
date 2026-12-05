# Chain min Remaining Indels

For decidable vertex equality, a chain numbered bijectively from `0` to `n+1` with the sink
last and exactly the consecutive edges, the exact-extrema indel estimate at `(v,i)` equals the
pairwise diagonal distance `Nat.dist (m - i) (n - pos(v))`. Both remainders use natural
subtraction: at the sink `n - (n + 1) = 0`, so the distance is `m - i`, hence zero at `i = m`.
