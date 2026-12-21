# Unary State

The run of a unary amortized structure `A` under the operation
sequence `f : ℕ → Op`, defined by `unaryState A f 0 = A.init` and
`unaryState A f (n + 1) = A.nxt (f n) (unaryState A f n)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`.)
