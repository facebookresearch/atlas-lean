# Shapley weight in a field

`tableWeight K n s = ((s - 1)! * (n - s)! : K) / (n! : K)` with
natural-number subtraction. When `(n.factorial : K) = 0` (for example in characteristic `p > 0`
with `p ≤ n`), Lean's `x / 0 = 0` convention gives `tableWeight K n s = 0`. Over `ℝ` (or any field
where `(n.factorial : K) ≠ 0`), `n!` is invertible and `tableWeight` is the genuine Shapley weight
(`shapleyWeight` is the real case).
