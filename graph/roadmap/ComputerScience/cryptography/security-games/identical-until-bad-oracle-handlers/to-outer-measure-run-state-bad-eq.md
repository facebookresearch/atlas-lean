# The two runs end in a bad state with the same probability

Let two stateful handlers
`H₁` and `H₂` be identical until bad, and run the same adaptive `OracleComp X Y α` program
with `runState` from a common initial state outside `Bad`. Then the `PMF.toOuterMeasure`
probabilities, in `ℝ≥0∞`, of the event that the final state lies in `Bad` are equal for the
two runs. There is no query bound and no finiteness hypothesis. This is the common
bad-event probability in the fundamental lemma of Bellare and Rogaway, Section 2, restricted
to normalized `PMF` handlers, non-dependent query and answer types, and an inductive program
with no private-coin operation.
