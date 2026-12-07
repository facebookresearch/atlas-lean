# Closure analysis predicts the value of a program

Let `σ` solve the closure-analysis
constraints of the program `P`. If a reachable state of the machine running `P` returns the
closure `v` to the empty continuation, then the label of the abstraction of `v` lies in
`σ P.tok`.
