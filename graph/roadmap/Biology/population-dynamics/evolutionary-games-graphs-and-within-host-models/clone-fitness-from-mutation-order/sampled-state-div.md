# Exact ratios at sampling

For a mutation tree `T`, fitnesses `F`, `ε` with `0 ≤ ε < 1`,
event times `t`, a sampling time `τ`, a list `L`, a state `x` with `0 ≤ x m` for every `m`, a
time `s` and nodes `k, l ∉ L` with `0 < x k` and `0 < x l`, the state
`y = sampledState T F ε t τ L (x, s)` has
`y k / y l = x k / x l * exp ((F k - F l) * (τ - s)) * ((1 - ε) ^ c k / (1 - ε) ^ c l)`, where
`c j = L.countP (fun e => T.parent e = j)` counts the events of `L` born from `j`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, proof of Proposition 1 (derived: with the jumps).
