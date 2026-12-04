# Population seeded by a deterministic source

For a source `f`, rates `b`, `d` and
randomness `ω = (e, Y)`, `seededClones f b d ω t` is the sum over `k : ℕ` with
`S_k ≤ ∫_0^t f` of `cellCount (cloneRates b d) 1 1 (Y k) (t - T_k)`, the size of clone `k` at
age `t - T_k`, where `S_k = e_0 + ⋯ + e_k` and `T_k = seedTime f e k` (an unsummable family has
sum `0`).

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1 (`Z(t) = ∑_{i : T_i ≤ t} Y_i(t - T_i)`).
