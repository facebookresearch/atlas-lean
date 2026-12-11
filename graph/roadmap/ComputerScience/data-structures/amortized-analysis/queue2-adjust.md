# Queue2 Adjust

Adjust a two-list queue `(xs, ys)`, where `xs` is the back,
newest first, and `ys` is the front, oldest first:
`queue2Adjust (xs, ys) = if ys = [] then ([], xs.reverse)
else (xs, ys)`. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Queue2`.)
