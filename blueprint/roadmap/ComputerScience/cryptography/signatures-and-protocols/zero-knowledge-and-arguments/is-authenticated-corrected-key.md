# Witness correction preserves authentication

For a length-`n` correlation over a
commutative ring, any witness vector `x` and coordinate `i`, the correction `x - u` updates the
receiver key to one that authenticates `x i` with the original tag `v i` under global key `Δ`.
For `n = 0` there are no coordinates to check. See QuickSilver, Fig. 5, step 4.
