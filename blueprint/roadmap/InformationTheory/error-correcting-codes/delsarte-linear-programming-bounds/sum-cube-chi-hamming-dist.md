# Distance summation on a cube character

For every natural `n` and `k`, support `S` of a
character, and binary word `x` of length `n`, summing the real-valued character `cubeChi n S`
over all words at Hamming distance `k` from `x` yields `cubeChi n S x` times the rational
value $K_k(|S|)$ cast to `ℝ`. The Boolean cube uses `true` for sign `+1` (binary `0`) and
`false` for sign `-1` (binary `1`). There is no averaging. At `k = 0` the sum includes `x`
itself; for `k > n` it is empty. For the adjacency eigenvalues, see F. J. MacWilliams and
N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Chapter 21, §3, Theorem 5.
