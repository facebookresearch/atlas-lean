# Integer Window

`min (max ⌊w * (n / m)⌋₊ 1) (n - 1)`: the window width `w` (in bases) times the informative
proportion `n / m`, floored and clamped to `[1, n - 1]`. The source sets `k = w q` with no rounding
rule. Used with `n ≥ 2` and `0 ≤ w`, where the natural floor is the integer floor.
