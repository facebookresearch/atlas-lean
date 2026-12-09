# Deterministic Moran version of the infinite quasispecies system: fixed points

Let
`f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`, let `a` be real, and let `ρ : ℕ → ℝ` have
nonnegative entries with `∑ₖ ρₖ = 1`. Then
`ρₖ = ∑_{i=0}^{k} ρᵢ f(i) e^{-a} a^{k-i} / (k-i)! / ∑_{i ≥ 0} ρᵢ f(i)` for every `k` iff `ρ` is a
stationary probability vector of the infinite class system.

Dalmau (2017), Section 2, notes this for `a > 0` and fitnesses satisfying Assumption (B),
`f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2 (the stationary solutions of (Eig∞) coincide with the fixed points of (DM∞)).
