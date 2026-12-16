# The Boolean distinguishing advantage is at most the bad probability

Let two
stateful handlers `H₁` and `H₂` be identical until bad, and run the same adaptive
`OracleComp X Y Bool` program with `runState` from a common initial state outside `Bad`.
Then `advantage` of the two output distributions, the absolute difference of their
probabilities of outputting `true`, is at most the real probability that the `H₁` run ends
in a state in `Bad`. There is no query bound and no finiteness hypothesis. This is the
Boolean-output form of the fundamental lemma of Bellare and Rogaway, Section 2, restricted
to normalized `PMF` handlers, non-dependent query and answer types, and an inductive program
with no private-coin operation.
