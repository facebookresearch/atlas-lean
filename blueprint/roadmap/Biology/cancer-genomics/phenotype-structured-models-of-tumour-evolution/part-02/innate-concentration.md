# Concentration on a single trait under innate immune pressure (Theorem 4.1)

Assume the
standing hypotheses (`r, d, μ, ν` continuous and positive on `[0, 1]`, `Ψ, ω` continuous and
positive on `[0, 1]²`, `k₁, k₂ > 0`), an innate pressure kernel `Ψ(x, y) = ψ(y)`, and that for
all `0 < ρ ≤ ρ⋆` and `0 < φ ≤ φ̄` the fitness `x ↦ r(x) - d(x) ρ - μ(x) φ` has a strict
maximizer on `[0, 1]`. Let `(n, ℓ, p)` be a classical solution with `n(0, ·) > 0`,
`ℓ(0, ·) ≥ 0` and `p(0, ·) > 0` on `[0, 1]`, and suppose `n(t, ·)` converges weakly to a finite
measure `n^∞` carried by `[0, 1]`. Write `ρ^∞ = n^∞(ℝ)`, `ℓ^∞ = effectorLimit M n^∞` and
`φ^∞ = ∫₀¹ ψ ℓ^∞`. Then:

1. for every `y ∈ [0, 1]`, `p(t, y) → (1/k₂) ∫ ω(x, y) dn^∞(x)` and `ℓ(t, y) → ℓ^∞(y)`;
2. the pressure `∫₀¹ ψ(y) ℓ(t, y) dy` tends to `φ^∞`;
3. `n^∞ = ρ^∞ δ_{x^∞}` with `ρ^∞ > 0`, where `x^∞` is the strict maximizer of
   `x ↦ r(x) - d(x) ρ^∞ - μ(x) φ^∞` on `[0, 1]`;
4. `ρ^∞ = max_{x ∈ [0, 1]} (r(x) - μ(x) φ^∞) / d(x)` and
   `φ^∞ = (ρ^∞ / k₂) ∫₀¹ ψ(y) ω(x^∞, y) / (ν(y) ρ^∞ + k₁) dy`;
5. `ρ^∞ ≥ (r(x) - μ(x) φ̄) / d(x)` for every `x ∈ [0, 1]`, that is,
   `ρ^∞ ≥ max_x (r(x) - μ(x) φ̄) / d(x)`; in particular
   `ρ^∞ ≥ min_x (r(x) - μ(x) φ̄) / d(x)`.

## Sources

- Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, Lemma 1, assumption (4.15), Theorem 4.1 with (4.16) and (4.17), Remark 4.2 with (4.12).
