# Queue3 Amortized

The rose-tree amortized balanced two-list queue. `empty` has
arity `0`; enqueue and dequeue have arity `1`; the invariant is
`xs.length ≤ ys.length`; the potential is twice the back length; and
cost is `queue3Cost`. Empty execution returns `([], [])` for every
argument list; enqueue on `[(xs, ys)]` is
`queue3Balance (x :: xs, ys)`; dequeue is
`queue3Balance (xs, ys.tail)`; other unary argument lists return
`([], [])`. The bounds are `0` for empty, `3` for enqueue, and `0`
for dequeue. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Queue3`.)
