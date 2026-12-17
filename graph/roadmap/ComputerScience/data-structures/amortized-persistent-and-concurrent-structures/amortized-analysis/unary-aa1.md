# Unary aa1

For every unary amortized structure `A`, operation sequence
`f : ℕ → Op`, and index `i`,
`unaryA A f i ≤ A.U (f i) (unaryState A f i)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`, `aa1`.)
