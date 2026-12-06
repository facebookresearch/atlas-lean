# Counting ordered pairs in large pinned-distance fibers

For a finite point set `P` in a
metric space and any natural threshold `t`, the number of ordered pairs `(x, y)` of distinct
points of `P` whose distance from the pin `x` has a fiber of size at least `t` equals the sum,
over pins and distinct attained distances with fibers of size at least `t`, of those fiber sizes.
Each fiber excludes its pin. The attained distances use the erase/image representation of
`distinctDistancesFrom`.

## Sources

- * [Mathlib, `Finset.card_eq_sum_card_image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L1017-L1023). * [Atlas, `distinctDistancesFrom`](https://github.com/facebookresearch/atlas-lean/blob/4c0f3fec8fbe595391443944eb3a072f798dca33/MathlibExt/Geometry/Metric.lean#L71-L75).
