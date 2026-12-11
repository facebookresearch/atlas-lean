# The two-clone formula is exact without later births from the pair (Eq. (11))

For a
mutation tree `T`, fitnesses `F`, `ε` with `0 < ε < 1`, event times `t`, a sampling time `τ`, a
list `L` of later events, a state-time pair `xs` with `0 ≤ xs.1 k` for every `k`, and a node
`i ≠ 0` with `i ∉ L`, `T.parent i ∉ L`, `0 < xs.1 (T.parent i)` and no event of `L` born from `i`
or from `T.parent i`: the state `y = sampledState T F ε t τ L (step T F ε t xs i)` has
`y i / (y i + y (T.parent i)) = twoCloneShare ε (F i) (F (T.parent i)) (τ - t i)`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (11) (derived).
