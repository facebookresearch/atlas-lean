# A graph game with nonnegative edge weights is convex

If `0 ≤ G.weight i j` for all
`i` and `j`, then `G.toGame` is convex: `v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)` for all coalitions
`S` and `T`.
