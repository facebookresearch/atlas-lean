# Queue2 Amortized

The rose-tree amortized two-list queue with adjustment after each
unary operation. `empty` has arity `0`; enqueue and dequeue have
arity `1`; the invariant is `True`; and the potential is `queuePhi`,
the back list's length. Empty execution returns `([], [])` for every
argument list; enqueue on `[(xs, ys)]` is `queue2Adjust (x :: xs, ys)`;
dequeue is `queue2Adjust (xs, ys.tail)`; other unary argument lists
return `([], [])`. Empty cost is `0`; enqueue costs
`1 + (if ys = [] then xs.length + 1 else 0)`; dequeue costs
`if ys.tail = [] then xs.length else 0`; other unary argument lists
cost `0`. The bounds are `0` for empty, `2` for enqueue, and `0` for
dequeue. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Queue2`.)
