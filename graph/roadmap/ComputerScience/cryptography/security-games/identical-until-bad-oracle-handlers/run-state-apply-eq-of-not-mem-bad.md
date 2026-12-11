# Whole runs agree at every good final state

Let two stateful handlers `H₁` and `H₂`
be identical until bad, and run the same adaptive `OracleComp X Y α` program with `runState`
from a common initial state outside `Bad`. Then the two runs give equal mass to every output
`x` paired with every final state `t` outside `Bad`. The hypotheses impose no pointwise
agreement on outcomes in `Bad` or on later steps, and there is no query bound and no
finiteness hypothesis. This is the good-final-state equality underlying the fundamental lemma of
Bellare and Rogaway, Section 2, restricted to normalized `PMF` handlers, non-dependent
query and answer types, and an inductive program with no private-coin operation.
