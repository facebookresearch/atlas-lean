# Unsatisfiability of a constraint graph

`unsat G` is the infimum over assignments
`a : V → S` of `#{e : V × Fin d | ¬ G.constraint e (a e.1) (a (G.graph.rot e).1)} / (#V * d)`,
the fraction of violated constraints over all ports.
