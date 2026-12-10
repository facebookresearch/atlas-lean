# The least solution predicts every binding

If a reachable state `ev e env k` of the
machine running the program `P` has an environment `env` that binds the name `x` to the closure
`c`, then the label of the abstraction of `c` lies in `leastSolution (constraints P) (var x)`.
