# Queue Exec

Totalized execution of the two-list queue, whose state `(xs, ys)`
has the back `xs` newest first and the front `ys` oldest first.
Empty returns `([], [])` for every argument list; enqueue on
`[(xs, ys)]` returns `(x :: xs, ys)`; dequeue on `[(xs, ys)]`
returns `([], xs.reverse.tail)` if `ys = []` and `(xs, ys.tail)`
otherwise. Every other unary argument list returns `([], [])`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Queue`, with arity-mismatched cases
totalized as stated.)
