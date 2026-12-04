# Non-counting part of the pattern transition matrix

For a deterministic automaton `M`, a
natural number `d` and weights `ρ`, the matrix `P` indexed by `𝒬' × 𝒬'` (with `𝒬'` the states
reached from the start state on words of length at least `d`) that keeps the entries
`T(p, q)` of the transition matrix `T = transMatrix M d ρ` whose target `q` is not a final state
of `M`, and is `0` at the others.

## Sources

- G. Nuel, L. Regad, J. Martin and A.-C. Camproux, Algorithms for Molecular Biology 5 (2010), 15, Methods, Proposition 2 (the matrices `P_{i+d}`).
