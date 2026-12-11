# Bad states stay bad for a whole run

If every step of a handler `H` from a state in
`Bad` gives mass zero to every answer paired with a state outside `Bad`, then running any
adaptive `OracleComp X Y α` program with `runState H` from a state in `Bad` gives mass zero
to every output paired with a state outside `Bad`. No condition is imposed on steps from a
good state, and the state, query, answer and output types need not be finite. This is the
absorbing-state observation underlying the fundamental lemma of Bellare and Rogaway,
Section 2, restricted to a normalized `PMF` handler, non-dependent query and answer types,
and an inductive program with no private-coin operation.
