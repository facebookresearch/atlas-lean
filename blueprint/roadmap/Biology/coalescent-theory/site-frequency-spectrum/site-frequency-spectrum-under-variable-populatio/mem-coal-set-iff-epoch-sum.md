# Mem coal Set iff epoch Sum

For `k > 0`, a vector `c` belongs to `coalSet n k` iff there are positive sizes
`y j` for `j < k`, factors `0 < x j < 1` for `j+1 < k`, and `x (k−1) = 0`, such that
`c i = epochSum k (choose(i+2,2)) x y` for every coordinate. No closure is taken.
