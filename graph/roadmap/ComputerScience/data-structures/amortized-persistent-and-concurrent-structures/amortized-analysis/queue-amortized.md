# Queue Amortized

The rose-tree amortized two-list queue. `empty` has arity `0`;
enqueue and dequeue have arity `1`; the invariant is `True`; execution
is `queueExec`; and the potential is the back list's length. Empty
cost is `0`, enqueue on a singleton argument list costs `1`, dequeue
on `[(xs, ys)]` costs `xs.length` if `ys = []` and `0` otherwise, and
arity-mismatched unary argument lists cost `0`. The bounds are `0`
for empty, `2` for enqueue, and `0` for dequeue.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Queue`.)
