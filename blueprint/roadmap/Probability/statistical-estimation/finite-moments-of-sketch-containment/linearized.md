# Linearized

For a nonempty finite query of size `N` and independent retention probability `0 < p ≤ 1`,
the mean sketch size `p*N` is positive. The first-order affine approximation of `x/k` at the
mean marked count and mean sketch size is `c + (X-c*K)/(p*N)`, where `X` is the retained
marked count, `K` the retained query size and `c` true containment. This expands at the mean,
not at an empty observed sketch. At `p = 0` the mean is `(0,0)`: along `(t,t)` and `(0,t)`
for `t > 0`, the quotient is respectively one and zero. Scoring the empty sketch zero does
not make a Taylor expansion at the origin valid.
