# The maximal bias equals the earthmover distance for pseudometrics bounded by `1`

For a
pseudometric `d` on a finite set of individuals (`d x x = 0`, `d x y = d y x` and
`d x z ≤ d x y + d y z` for all `x, y, z`) with `d x y ≤ 1` for all `x, y`, and probability
distributions `S` and `T` on it (nonnegative entries summing to `1`), the maximal
statistical-parity bias of classifiers that are individually fair with respect to `d` equals
the `d`-earthmover distance between `S` and `T`: `maximalBias d S T = earthmover d S T`
(Dwork et al. (2012), Theorem 3.3, inequalities (9) and (10)).
