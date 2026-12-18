# Dyn Tab1 Amortized

The rose-tree amortized insert-only dynamic table, with states
`(n, l) : ℕ × ℕ`. `empty` has arity `0` and `ins` arity `1`; the
invariant is `dynTab1Inv` and the potential is `2 * n - l` over `ℝ`.
Empty execution returns `(0, 0)` for every argument list; insertion
on `[(n, l)]` returns
`(n + 1, if n < l then l else if l = 0 then 1 else 2 * l)`, and other
insertion argument lists return `(0, 0)`. Empty cost is `1`,
insertion on `[(n, l)]` costs `if n < l then 1 else n + 1`, and other
insertion argument lists cost `0`; the bounds are `1` for empty and
`3` for insertion. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Dyn_Tab1`.)
