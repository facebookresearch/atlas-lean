# Basin condition of the infinite quasispecies system

For fitnesses `f : ℕ → ℝ`, a real
`a`, a sequence `y₀ : ℕ → ℝ` and an index `i`, let `I(f)` be the set of `j` with
`f(j) e^{-a} > 1` and `f(m) < f(j)` for all `m > j`, and let `i⁻` be the largest element of
`I(f)` smaller than `i`, or `-1` if there is none. The condition is that `y₀ₖ = 0` for every
`k ≤ i⁻` and `y₀ₘ > 0` for some `m` with `i⁻ < m ≤ i`.

Dalmau (2017), Theorem 3.1, uses this condition for `i = i_h ∈ I(f) = {i₁ < ⋯ < i_N}`, where
`i⁻ = i_{h-1}` with the convention `i₀ = -1`, for `a > 0` and fitnesses satisfying
Assumption (B): `f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Theorem 3.1.
