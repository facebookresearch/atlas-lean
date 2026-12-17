# An output event differs by at most the bad probability

Let two stateful handlers
`H₁` and `H₂` be identical until bad, run the same adaptive `OracleComp X Y α` program with
`runState` from a common initial state outside `Bad`, and let `E` be any set of outputs.
Then the absolute difference of the two output distributions' real probabilities of `E` is at
most the real probability that the `H₁` run ends in a state in `Bad`. There is no query
bound, finiteness or measurability hypothesis: probabilities of sets are read under
`PMF.toOuterMeasure`. This is the fundamental lemma of Bellare and
Rogaway, Section 2 (see also Shoup, Lemma 1, and Boneh and Shoup, Theorem 4.7), restricted
to normalized `PMF` handlers, non-dependent query and answer types, and an inductive program
with no private-coin operation.
