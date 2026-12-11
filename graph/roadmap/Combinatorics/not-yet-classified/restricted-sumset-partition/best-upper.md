# Best Upper

The comparison function `N / log N`, as a real number, from the upper bound of [ESS89]
on the least admissible `k` (`1 ≤ k ≤ N`) for which `Property25 k N` fails. With Lean's
conventions
`Real.log 0 = Real.log 1 = 0` and division by zero giving `0`, its value at `N = 0, 1`
is `0`.
