# Proximity transition probability

`transition w i q a b = T_i(a | b; q)`, the probability
that position `i` carries base `a` at the end of a branch of proximity `q` given base `b` at its
start: `q 𝟙{a = b} + (1 - q) w i a` (`transition_apply`). It is the entry from `b` to `a` of the
sticky kernel `ProbabilityTheory.stickyKernel (w i) q`.

## Sources

- Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (17).
