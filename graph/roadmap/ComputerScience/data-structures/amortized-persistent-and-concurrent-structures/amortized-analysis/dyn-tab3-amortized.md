# Dyn Tab3 Amortized

The rose-tree amortized dynamic table with insertion and
deletion, with states `(n, l) : ℕ × ℕ`, invariant `dynTab3Inv`, and
potential `dynTab3Phi`. `empty` has arity `0`; `ins` and `del` have
arity `1`. Empty execution returns `(0, 0)` for every argument list.
Insertion on `[(n, l)]` returns
`(n + 1, if n < l then l else if l = 0 then 1 else 2 * l)`; deletion
returns `(n - 1, if n ≤ 1 then 0 else if 4 * (n - 1) < l then l / 2
else l)`, with truncated natural subtraction and division; other
unary argument lists return `(0, 0)`. Empty cost is `1`; insertion
costs `if n < l then 1 else n + 1`; deletion costs
`if n ≤ 1 then 1 else if 4 * (n - 1) < l then n else 1`; other unary
argument lists cost `0`. The bounds are `1`, `3`, and `2` for empty,
insertion, and deletion. (T. Nipkow, "Amortized Complexity",
AFP 2014, `Amortized_Examples.thy`, `Dyn_Tab3`.)
