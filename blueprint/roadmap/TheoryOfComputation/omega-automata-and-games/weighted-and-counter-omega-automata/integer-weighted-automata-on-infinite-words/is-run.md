# Runs of an integer weighted automaton

For a transition relation
`σ : Q → A → Q → ℤ → Prop` and an initial state `q₀`, a run on an infinite word
`w : ℕ → A` is a state sequence `q : ℕ → Q` with weights `z : ℕ → ℤ` such that `q 0 = q₀`
and `σ (q j) (w j) (q (j + 1)) (z j)` for every `j`.
