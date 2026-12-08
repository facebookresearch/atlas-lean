# The maximal bias is at most the earthmover distance

For a task metric `d` with
`0 ≤ d x y` for all `x, y` and probability distributions `S` and `T` on a finite set of
individuals (nonnegative entries summing to `1`), the maximal statistical-parity bias of
classifiers that are individually fair with respect to `d` is at most the `d`-earthmover
distance between `S` and `T`: `maximalBias d S T ≤ earthmover d S T` (Dwork et al. (2012),
Theorem 3.3, inequality (9), stated there for a metric `d`).
