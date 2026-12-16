# Union bound for a scan, weighted by the expected count

Let `A : ι → Set Ω` be a finite
family of events, `N : ι → Ω → ℕ` statistics, `pass : ι → ℕ → Prop` tests and `a ≥ 0`. If
`P(A i ∩ {n ≤ N i}) ≤ P(A i) · a` for every `i` and every `n` with `pass i n`, then
`P(∃ i, ω ∈ A i ∧ pass i (N i ω)) ≤ expectedCount μ A · a`, where
`expectedCount μ A = ∑ i, P(A i)`. The proof applies the hypothesis at the least passing count
of each `i`. Neither monotonicity of the tests nor independence between the `A i` is
needed.
