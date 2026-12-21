# Queue3 Cost

The totalized natural-number cost of the balanced queue. Empty
costs `0` for every argument list. Enqueue on `[(xs, ys)]` costs
`1 + (if xs.length + 1 ≤ ys.length then 0 else
xs.length + 1 + ys.length)`; dequeue on `[(xs, ys)]` costs
`if xs.length ≤ ys.length - 1 then 0 else
xs.length + (ys.length - 1)`, with truncated natural subtraction.
Every other unary argument list costs `0`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Queue3`, with arity-mismatched cases
totalized as stated.)
