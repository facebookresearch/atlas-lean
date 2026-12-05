# Fractional-linear comparison for binomial offspring

**Fractional-linear comparison for binomial offspring** (Bürger 2026, Theorem 4.4, with the
parametrization (4.16)–(4.17)). Let `k ≥ 2` and let `p ∈ [0, 1]` satisfy `k p > 1` and `p < 1`,
and let `q` be the extinction probability of the Galton–Watson process with offspring law
`Bin(k, p)` (Mathlib's `binomial k p`), whose generating function is `φ x = (1 - p + p x) ^ k`.
Then `q = ξ ^ k` for some `ξ ∈ (0, 1)` with `p = (1 - ξ) / (1 - ξ ^ k)`, and the fractional-linear
function `φ_FL = fracLinearMatch q γ` with value `q` and slope `γ = extinctionRate (binomial k p)`
at `q` satisfies `φ_FL x ≤ φ x` for every `x ∈ [0, 1]`, with equality iff `x = q` or `x = 1`.
