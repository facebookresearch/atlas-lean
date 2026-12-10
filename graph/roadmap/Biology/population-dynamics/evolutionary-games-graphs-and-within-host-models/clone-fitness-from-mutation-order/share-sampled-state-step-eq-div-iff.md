# Exact share equation for one clone (Eqs. (9)–(12) without approximation)

For a mutation
tree `T`, fitnesses `F`, `ε` with `0 < ε < 1`, event times `t`, a sampling time `τ`, a list `L`
of later events, a state-time pair `xs` with `0 ≤ xs.1 k` for every `k`, a node `i ≠ 0` with
`i ∉ L`, `T.parent i ∉ L`, `0 < xs.1 (T.parent i)` and `t i < τ`, and `0 < a`, `0 < b`: the
state `y = sampledState T F ε t τ L (step T F ε t xs i)` has
`y i / (y i + y (T.parent i)) = a / (a + b)` iff `F (T.parent i) - F i` equals
`1 / (τ - t i) * log (ε / (1 - ε) * ((1 - ε) ^ c i / (1 - ε) ^ c (T.parent i)) * (b / a))`,
where `c j = L.countP (fun e => T.parent e = j)` counts the events of `L` born from `j`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eqs. (9)–(12) (derived: with the jumps).
