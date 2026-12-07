# Observational equivalence of heap graphs

Two heap graphs `H` and `H'` over the same type
of addresses are observationally equivalent when they have the same root addresses and, from every
address that is reachable in `H`, the same pointers. Neither the cells that are not reachable nor
the pointers stored in them are compared. This is equality of the parts of the two heaps that a
running program can reach, not a contextual equivalence of programs.
