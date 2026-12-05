# Reverse acceptance

The reverse language of the integer weighted automaton with
transition relation `σ`, initial state `q₀` and final states `F`: an infinite word `w` is
accepted when some run `(q, z)` on `w` has a prefix through some transition `n` whose
reversed prefix weight `reversePrefixWeight z n` is `0` and which reaches a final state
`q (n + 1) ∈ F`.
