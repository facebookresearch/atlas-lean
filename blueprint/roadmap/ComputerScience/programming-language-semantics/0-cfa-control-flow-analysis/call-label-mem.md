# Closure analysis is sound at every call

Let `P` be a well-labelled program and let `σ`
solve the closure-analysis constraints of `P`. If a reachable state of the machine running `P`
returns the closure `v` to a function frame `fn l c k`, and `app fn arg l` is an application of
`P`, then the label of the abstraction of `c` lies in `σ fn.tok` and the label of the abstraction
of `v` lies in `σ arg.tok`.
