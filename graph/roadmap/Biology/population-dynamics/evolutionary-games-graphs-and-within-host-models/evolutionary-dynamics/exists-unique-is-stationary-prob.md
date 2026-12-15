# Stationary states of the infinite quasispecies system

Let `a ≥ 0` and let `f : ℕ → ℝ`
be positive fitnesses with `f(k) → 1`. For every `i ∈ I(f)`, that is every `i` with
`f(i) e^{-a} > 1` and `f(j) < f(i)` for all `j > i`, there is exactly one stationary probability
vector `ρ` of the infinite class system with `ρ₀ = ⋯ = ρ_{i-1} = 0 < ρᵢ`.

Dalmau (2017), Proposition 2.2, states, for `a > 0` and fitnesses satisfying Assumption (B)
(`f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`), that the system has as many stationary solutions
as `I(f)` has elements, and that the solution associated with `i ∈ I(f)` has
`ρ₀ = ⋯ = ρ_{i-1} = 0 < ρᵢ`. The condition that `f(i) e^{-a} ≠ 1` for every `i` with
`f(j) < f(i)` for all `j > i` corrects the count; with it, the count is
`exists_recordSet_equiv_isStationaryProb`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2, Proposition 2.2.
