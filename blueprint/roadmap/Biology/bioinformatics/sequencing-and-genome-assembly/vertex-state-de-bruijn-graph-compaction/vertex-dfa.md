# Vertex automaton

The deterministic finite automaton `(Q, Σ′, δ, q₀, Q′)` of a vertex: input
symbols are the pairs `(front, back)` of extensions, `none` standing for `ε`; the transition
function is `step`, the initial state is `unvisited`, and the accept states are the visited states.

## Sources

- Khan and Patro (2021), doi:10.1093/bioinformatics/btab309, Section 4.3 (the automaton model, states, input symbols, initial and accept states).
