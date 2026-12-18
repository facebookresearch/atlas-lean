# Dyn Tab2 Amortized

The rose-tree amortized dynamic table with real growth factor
`c` and coefficient `a`, assuming `1 < c` and `c / (c - 1) ≤ a`.
States are `(n, l) : ℕ × ℕ`; `empty` has arity `0` and `ins` arity
`1`; the invariant and potential are `dynTab2Inv a c` and
`dynTab2Phi a c`. Empty execution returns `(0, 0)` for every argument
list, insertion on `[(n, l)]` is `dynTab2Ins c (n, l)`, and other
insertion argument lists return `(0, 0)`. Empty cost is `1`,
insertion on `[(n, l)]` costs `if n < l then 1 else n + 1`, and other
insertion argument lists cost `0`; the bounds are `1` for empty and
`a + 1` for insertion. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Dyn_Tab2`.)
