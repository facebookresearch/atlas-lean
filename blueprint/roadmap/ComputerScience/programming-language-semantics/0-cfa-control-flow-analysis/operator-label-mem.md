# Closure analysis is sound at every application site

Let `P` be a well-labelled program
and let `σ` solve the closure-analysis constraints of `P`. If a reachable state of the machine
running `P` returns the closure `c` to an argument frame `ar l arg env k`, and `app fn arg l` is
an application of `P`, then the label of the abstraction of `c` lies in `σ fn.tok`.
