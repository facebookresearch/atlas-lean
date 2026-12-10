# Level decomposition of an expected mutation count

On a measurable space `Ω` with a
measure `μ`, let `N k` (`k ∈ ℕ`) be measurable `ℕ`-valued counts, `R k i` (`k, i ∈ ℕ`) measurable
real variables, `g k : ℝ → ℝ≥0∞` measurable functions and `c : ℕ → ℝ≥0∞`. If `N k` and `R k i`
are independent for all `k, i` and `∫⁻ g k (R k i) dμ = c k` for all `k, i`, then
`∫⁻ ∑_k ∑_{i < N k} g k (R k i) dμ = ∑_k (∫⁻ N k dμ) c k`.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 2, proof of Theorem 1 (the expected count as a sum over the levels `[T_j, T_{j+1})`).
