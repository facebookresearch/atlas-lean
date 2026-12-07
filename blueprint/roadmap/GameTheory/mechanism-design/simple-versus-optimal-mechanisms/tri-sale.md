# Sale probability of a triangular bidder

The total function
`triSale v q p = if v < p then 0 else v q / (p (1 - q) + v q)`. For `v ≥ 0`, `0 ≤ q ≤ 1` and a
positive price `p` it is the probability that `Tri(v, q)` accepts `p` (`triSale_mem`), from the
CDF in eq. (4) of the author version of Alaei et al. (2019): `v q / (p (1 - q) + v q)` for
`p ≤ v` and `0` for `p > v`; at `p = v > 0` it is the atom `q`, which buys at equality. At a
negative price it need not lie in `[0, 1]` (`triSale 2 (1/2) (-1) = 2`).
