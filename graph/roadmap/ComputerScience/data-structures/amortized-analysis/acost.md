# Acost

The amortized cost of applying `f` to the argument states `ss` in
`A`: `acost A f ss = (A.cost f ss : ℝ) + A.Phi (A.exec f ss) -
(ss.map A.Phi).sum`. The potentials of all argument states are
subtracted; no invariant or arity hypothesis is part of the
definition. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.)
