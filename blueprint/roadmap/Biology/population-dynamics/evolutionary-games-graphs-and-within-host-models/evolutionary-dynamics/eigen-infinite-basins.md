# Basins of attraction of the infinite quasispecies system

Let `a > 0`, let `f : ℕ → ℝ` be
positive fitnesses with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, and let `I(f)` be the set of `i`
with `f(i) e^{-a} > 1` and `f(j) < f(i)` for all `j > i`. For every `i ∈ I(f)` let `ρⁱ` be a
stationary probability vector of the infinite class system with `ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ`,
and let `i⁻` be the largest element of `I(f)` smaller than `i`, or `-1` if there is none. Let `y`
solve the infinite class system with `y(0)` having nonnegative entries summing to one. Then, for
every `i ∈ I(f)`, `yₖ(t) → ρⁱₖ` as `t → ∞` for every `k` iff `yₖ(0) = 0` for every `k ≤ i⁻` and
`yₘ(0) > 0` for some `m` with `i⁻ < m ≤ i`; in that case `∑ₖ |yₖ(t) - ρⁱₖ| → 0`. If moreover
`f(i) e^{-a} ≠ 1` for every `i` with `f(j) < f(i)` for all `j > i`, and `y(0)` satisfies that
condition for no `i ∈ I(f)`, then `yₖ(t) → 0` for every `k`.

Dalmau (2017), Theorem 3.1, states the last clause without the condition on `f(i) e^{-a}`; the
condition corrects it.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Theorem 3.1.
