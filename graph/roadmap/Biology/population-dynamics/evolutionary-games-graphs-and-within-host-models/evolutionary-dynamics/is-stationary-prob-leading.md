# Leading index of a stationary state of the infinite quasispecies system

Let `a > 0` and
let `f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`. Every stationary probability vector `ρ` of
the infinite class system has an index `i` with `ρ₀ = ⋯ = ρ_{i-1} = 0 < ρᵢ` such that, for every
`j > i`, `f(j) < f(i)` and `ρⱼ > 0`; its mean fitness `∑ₖ ρₖ f(k)` is `f(i) e^{-a}`, and
`f(i) e^{-a} ≥ 1`. In particular `i ∈ I(f)` whenever `f(i) e^{-a} ≠ 1`.

Dalmau (2017) works with `a > 0` and fitnesses satisfying Assumption (B), which also asks
`f(0) > f(k)` for `k ≥ 1`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2 (the stationary solutions of Proposition 2.2) and Section 6 (the mean-fitness argument); derived here in this form.
