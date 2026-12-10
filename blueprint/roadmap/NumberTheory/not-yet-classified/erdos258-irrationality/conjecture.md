# Conjecture

Erdős Problem #258 [EP-258] (cf. [ErSt71], [Er48]): sequence of positive
integers with limit at infinity, divisor-function weighted series, and its
irrationality question. Clause list from the source: (1) quantifier domain
`a : ℕ → ℕ` for `(a₁, a₂, …)`; (2) positivity `∀ n, 0 < a n`; (3) divergence
`Filter.Tendsto a Filter.atTop Filter.atTop` for `aₙ → ∞`; (4) `τ(n)` is
`(Nat.divisors (n + 1)).card`; (5) denominator `∏ i ∈ Finset.range (n + 1), (a i : ℝ)`
for `a₁ ⋯ aₙ₊₁`; (6) claim `Irrational` of `∑' n : ℕ, τ(n + 1) / (a₁ ⋯ aₙ₊₁)`.
UnsolvedMath record `EP-258`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
