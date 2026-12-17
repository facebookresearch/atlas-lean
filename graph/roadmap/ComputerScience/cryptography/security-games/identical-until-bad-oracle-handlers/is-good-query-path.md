# Is Good Query Path

A sequence of states `s₀ = s 0, …, s n` (a function `Fin (n + 1) → σ`) such that for every
`i < n` the state `s i` is not in `Bad` and some query `x` and answer `y` satisfy
`(y, s (i + 1)) ∈ (H (s i) x).support`. The final state `s n` may lie in `Bad`.
