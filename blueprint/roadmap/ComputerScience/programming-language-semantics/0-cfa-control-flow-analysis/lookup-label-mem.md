# Closure analysis predicts every binding

Let `σ` solve the closure-analysis constraints of
the program `P`. If a reachable state `ev e env k` of the machine running `P` has an environment
`env` that binds the name `x` to the closure `c`, then the label of the abstraction of `c` lies in
`σ (var x)`.
