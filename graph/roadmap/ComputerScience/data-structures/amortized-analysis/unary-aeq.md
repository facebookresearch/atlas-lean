# Unary aeq

For every unary amortized structure `A`, operation sequence
`f : ℕ → Op`, and natural number `n`,
`∑ i ∈ Finset.range n, A.T (f i) (unaryState A f i) =
(∑ i ∈ Finset.range n, unaryA A f i) - A.Phi (unaryState A f n)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`, `aeq`.)
