# Concentration on a single trait under adaptive immune pressure (Theorem 4.2)

Assume
the standing hypotheses (`r, d, μ, ν` continuous and positive on `[0, 1]`, `Ψ, ω` continuous
and positive on `[0, 1]²`, `k₁, k₂ > 0`), and that for all `0 < ρ ≤ ρ⋆` and every `ℓ`
continuous on `[0, 1]` with `0 ≤ ℓ ≤ ℓ̄` there, the fitness
`x ↦ r(x) - d(x) ρ - μ(x) ∫₀¹ Ψ(x, y) ℓ(y) dy` has a strict maximizer on `[0, 1]`. Let
`(n, ℓ, p)` be a classical solution with `n(0, ·) > 0`, `ℓ(0, ·) ≥ 0` and `p(0, ·) > 0` on
`[0, 1]`, and suppose `n(t, ·)` converges weakly to a finite measure `n^∞` carried by
`[0, 1]`. Write `ρ^∞ = n^∞(ℝ)` and `ℓ^∞ = effectorLimit M n^∞`. Then:

1. for every `y ∈ [0, 1]`, `p(t, y) → (1/k₂) ∫ ω(x, y) dn^∞(x)` and `ℓ(t, y) → ℓ^∞(y)`;
2. `ℓ^∞` is continuous on `[0, 1]`;
3. `n^∞ = ρ^∞ δ_{x^∞}` with `ρ^∞ > 0`, where `x^∞` is the strict maximizer of
   `x ↦ r(x) - d(x) ρ^∞ - μ(x) ∫₀¹ Ψ(x, y) ℓ^∞(y) dy` on `[0, 1]`;
4. `ρ^∞ = max_{x ∈ [0, 1]} (r(x) - μ(x) ∫₀¹ Ψ(x, y) ℓ^∞(y) dy) / d(x)` and
   `ℓ^∞(y) = (ρ^∞ / k₂) ω(x^∞, y) / (ν(y) ρ^∞ + k₁)` for every `y ∈ [0, 1]`.

## Sources

- Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.4, assumption (4.18) and Theorem 4.2.
