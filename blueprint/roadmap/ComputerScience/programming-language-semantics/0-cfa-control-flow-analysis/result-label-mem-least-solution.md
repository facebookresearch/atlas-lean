# The least solution predicts the value of a program

If a reachable state of the machine
running the program `P` returns the closure `v` to the empty continuation, then the label of the
abstraction of `v` lies in `leastSolution (constraints P) P.tok`.
