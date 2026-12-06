# Moran Step

One-step transition probability `p(i,j)` of Ewens' two-allele Moran chain, with mutation
probabilities `u` and `v` for `0 ≤ u, v ≤ 1` (Ewens, as in Fulman (2024)): `moranDown` one step
below `i`, `moranUp` one step above `i`, `1 - p(i,i-1) - p(i,i+1)` at `i` itself, and `0` elsewhere,
so rows sum to one by construction.
