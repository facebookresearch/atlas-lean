# Bounded-error computation

A query algorithm computes `f` on the promise domain `D`
with error at most `ε`, run with the oracle `O x` on the input `x`, when the Born weight of the
outcome `f x` is at least `1 - ε` for every `x ∈ D`, i.e. `1 - ε ≤ outputProb (O x) (f x)`: the
probability of outputting `f x` when `O x` is unitary.
