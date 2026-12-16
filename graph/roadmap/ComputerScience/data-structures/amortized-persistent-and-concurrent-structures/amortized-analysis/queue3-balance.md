# Queue3 Balance

Balance a two-list queue `(xs, ys)`, where `xs` is the back,
newest first, and `ys` is the front, oldest first. It is unchanged
if `xs.length ≤ ys.length`, and otherwise equals
`([], ys ++ xs.reverse)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Queue3`.)
