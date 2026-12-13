# Unary A

The amortized cost of operation `i` in the run of `A` under
`f : ℕ → Op`: `PotentialMethod.amortizedCost A.Phi (unaryState A f)
(fun i => A.T (f i) (unaryState A f i)) i`, that is, the actual cost
plus the potential of state `i + 1` minus the potential of state `i`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`.)
