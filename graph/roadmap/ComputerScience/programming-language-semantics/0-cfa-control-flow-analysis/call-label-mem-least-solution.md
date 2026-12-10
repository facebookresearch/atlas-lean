# The least solution is sound at every call

Let `P` be a well-labelled program. If a
reachable state of the machine running `P` returns the closure `v` to a function frame
`fn l c k`, and `app fn arg l` is an application of `P`, then the label of the abstraction of `c`
lies in `leastSolution (constraints P) fn.tok` and the label of the abstraction of `v` lies in
`leastSolution (constraints P) arg.tok`.
