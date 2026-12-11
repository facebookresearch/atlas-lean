# Multipop Amortized

The rose-tree amortized stack with multipop. `empty` has arity
`0`; `push x` and `pop n` have arity `1`; the invariant is `True`;
the potential is the stack length. Empty execution returns `[]` for
every argument list, push on `[xs]` is `x :: xs`, pop on `[xs]` is
`xs.drop n`, and other unary argument lists return `[]`. Empty and
push cost `1` (push for every argument list), pop on `[xs]` costs
`min n xs.length`, and other pop argument lists cost `0`; the bounds
are `1` for empty, `2` for push, and `0` for pop.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Multipop`.)
