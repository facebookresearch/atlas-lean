# Median Contig Depth

The median read depth along a contig of `ℓ` bases, where base `i` lies at genome positions
`pos i : Fin k → Fin G` in the `k` copies: with the `ℓ` read depths `contigDepth L starts (pos i)`
sorted increasingly, the middle one for odd `ℓ`, and the mean of the two middle ones for even
`ℓ ≥ 2` (`0` for `ℓ = 0`).
