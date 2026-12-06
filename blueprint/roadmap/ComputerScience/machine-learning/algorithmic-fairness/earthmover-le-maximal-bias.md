# The earthmover distance is at most the maximal bias for pseudometrics bounded by `1`

**The earthmover distance is at most the maximal bias for pseudometrics bounded by
`1`.** Let
`d` be a pseudometric on a finite set of individuals (`d x x = 0`, `d x y = d y x` and
`d x z ≤ d x y + d y z` for all `x, y, z`) with `d x y ≤ 1` for all `x, y`, and let `S` and
`T` be probability distributions on it (nonnegative entries summing to `1`). Then the
`d`-earthmover distance between `S` and `T` is at most the maximal statistical-parity bias of
classifiers that are individually fair with respect to `d`:
`earthmover d S T ≤ maximalBias d S T` (Dwork et al. (2012), Theorem 3.3, inequality (10),
stated there for a metric `d`).
