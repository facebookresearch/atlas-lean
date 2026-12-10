# Seir Step

One step of the deterministic discrete-time SEIR recursion with infection
rate `α`, incubation rate `σ` and recovery rate `γ`: it sends `(s, e, i, r)` to
`(s - α s i, e + α s i - σ e, i + σ e - γ i, r + γ i)`.
