# Basins of attraction of the infinite deterministic Moran quasispecies model

Let `a > 0`,
let `f : ℕ → ℝ` be positive fitnesses with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, and let
`I(f)` be the set of `i` with `f(i) e^{-a} > 1` and `f(j) < f(i)` for all `j > i`. For every
`i ∈ I(f)` let `ρⁱ` be a stationary probability vector of the infinite class system with
`ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ`, and let `i⁻` be the largest element of `I(f)` smaller than `i`, or
`-1` if there is none. Let `y : ℕ → ℕ → ℝ` have `y(0)` with nonnegative entries summing to one
and `yₖ(n + 1) = ∑_{i=0}^{k} yᵢ(n) f(i) e^{-a} a^{k-i} / (k-i)! / ∑_{i ≥ 0} yᵢ(n) f(i)` for all `n`
and `k`. Then, for every `i ∈ I(f)`, `yₖ(n) → ρⁱₖ` as `n → ∞` for every `k` iff `yₖ(0) = 0` for
every `k ≤ i⁻` and `yₘ(0) > 0` for some `m` with `i⁻ < m ≤ i`; in that case
`∑ₖ |yₖ(n) - ρⁱₖ| → 0`. If moreover `f(i) e^{-a} ≠ 1` for every `i` with `f(j) < f(i)` for all
`j > i`, and `y(0)` satisfies that condition for no `i ∈ I(f)`, then `yₖ(n) → 0` for every `k`.

Dalmau (2017) states this, by analogy with Theorem 3.1, with the last clause without the
condition on `f(i) e^{-a}`; the condition corrects it.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2 (the model (DM∞)) and the sentence after Theorem 3.3.
