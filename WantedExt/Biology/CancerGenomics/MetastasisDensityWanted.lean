/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.MetastasisDensity

/-!
# Malthusian growth of a two-dimensional metastasis density with angiogenesis

Benzekry's well-posedness, Malthusian eigenproblem and asymptotic theorem for the density
`ρ(t, x, θ)` of metastases structured by size `x` and angiogenic capacity `θ`, transported by the
Hahnfeldt field `G` on the square `Ω = (1, b)²` with a nonlocal birth condition on `Γ = ∂Ω`
(`Domains.Biology.CancerGenomics.MetastasisDensity`). The spectral equation for the Malthus
parameter `λ₀` is proved there (`existsUnique_malthusTransform_eq_one`); this file records the
semigroup, eigenvector and entropy results.

## References

* S. Benzekry, "Mathematical analysis of a two-dimensional population model of metastatic growth
  including angiogenesis", arXiv:1009.2863 (2010), Corollary 3.1, Propositions 3.3, 4.1, 4.2 and
  4.3, Theorem 4.1, <https://doi.org/10.48550/arXiv.1009.2863>.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.MetastasisDensityWanted

open Domains.Biology.CancerGenomics.HahnfeldtAngiogenesis
open Domains.Biology.CancerGenomics.MetastasisDensity

/-- **Malthusian growth of a two-dimensional metastasis density with angiogenesis.** Let
`G(x, θ) = (a x log (θ / x), c x - d θ x ^ (2 / 3))` with `a > 0`, `0 < d < c`, on
`Ω = (1, b)²`, `b = (c / d) ^ (3 / 2)`, with outward normal `ν` on `Γ = ∂Ω`, arc length `dσ`, and
forward flow `Φ_τ(σ)`. Assume the hypotheses (9): `β` bounded, measurable and nonnegative, `N`
measurable, Lipschitz and nonnegative on `Γ` with `∫_Γ N dσ = 1` and support compact in
`Γ \ {(b, b)}` (`Data`). Consider `∂_t ρ + div (G ρ) = 0` in `Ω`,
`-G · ν ρ(t, σ) = N(σ) ∫_Ω β ρ(t) + f(t, σ)` on `Γ`, `ρ(0) = ρ⁰`, with weak solutions in
`C([0, ∞); L¹(Ω))` (`IsWeakSolution`), and the operator `A V = -div (G V)` with domain
`{V ∈ W^div(Ω) | -G · ν γ(V) = N ∫_Ω β V}` (`IsGeneratorPair`) and its adjoint `A*`
(`IsAdjointPair`).

1. **Well-posedness.** For `ρ⁰ ∈ L¹(Ω)` and `f ∈ L¹((0, ∞) × Γ)` there is exactly one weak
   solution. There is a strongly continuous semigroup `e^{tA}` on `L¹(Ω)` with generator `A`
   (`IsGeneratedSemigroup`), positive, with `‖e^{tA}‖ ≤ e^{t ‖β‖_{L^∞(Ω)}}`, such that every weak
   solution is `ρ(t) = e^{tA} ρ⁰ + (T f)(t)`, where `T f` is the weak solution with initial data
   `0`. If `ρ⁰ ≥ 0` and `f ≥ 0` almost everywhere, then `ρ(t) ≥ 0` almost everywhere.
2. **Malthusian eigenproblem.** If `∫₀^∞ ∫_Γ β(Φ_τ(σ)) N(σ) dσ dτ > 1` (`malthusTransform` at
   `0`), the normalized eigenproblem `A V = λ V`, `A* Ψ = λ Ψ`, `λ > 0`, `∫_Ω V Ψ = 1`, `Ψ ≥ 0`,
   `∫_Γ N Ψ dσ = 1` (`IsNormalizedEigentriple`) has exactly one solution `(λ₀, V, Ψ)`. Its
   eigenvalue solves `∫₀^∞ ∫_Γ β(Φ_τ(σ)) N(σ) e^{-λ₀ τ} dσ dτ = 1`, and for almost every
   `(τ, σ) ∈ (0, ∞) × Γ`, `V(Φ_τ(σ)) = C N(σ) e^{-λ₀ τ} / |J_Φ(τ, σ)|` for a constant `C > 0`, with
   `|J_Φ(τ, σ)| = -G · ν(σ) exp (∫₀^τ div G(Φ_s(σ)) ds)` (`Params.jacobianAbs`), and
   `Ψ(Φ_τ(σ)) = e^{λ₀ τ} ∫_τ^∞ β(Φ_s(σ)) e^{-λ₀ s} ds`.
3. **Asymptotic behavior.** If moreover `β - μ Ψ ≥ 0` almost everywhere on `Ω` for some `μ > 0`,
   then for `ρ⁰ ∈ L¹(Ω)`, `f ∈ L¹((0, ∞) × Γ)`, the weak solution `ρ`, the trace `ψ` of `Ψ` on `Γ`
   (`IsBoundaryTrace`) and `m(t) = ∫_Ω ρ⁰ Ψ + ∫₀^t e^{-λ₀ s} ∫_Γ f(s, σ) ψ(σ) dσ ds`, every `t ≥ 0`
   satisfies `‖ρ(t) e^{-λ₀ t} - m(t) V‖_{L¹_Ψ} ≤ e^{-μ t} (‖ρ⁰ - m(0) V‖_{L¹_Ψ} +`
   `2 ∫₀^t e^{-(λ₀ - μ) s} ∫_Γ |f(s, σ)| ψ(σ) dσ ds)`, where `‖u‖_{L¹_Ψ} = ∫_Ω |u| Ψ`.

The eigentriple is unique only under its normalizations: `(λ₀, 2 V, Ψ)` also solves
`A V = λ V` and `A* Ψ = λ Ψ`.

Source: S. Benzekry, arXiv:1009.2863 (2010), Corollary 3.1, Theorem 4.1 and Propositions 4.1 and
4.2 (iii) for 1, Proposition 3.3 with the eigenproblem (17) and equations (18)–(20) for 2, and
Proposition 4.3 for 3. -/
theorem_wanted malthusian_growth_of_metastasis_density (p : Params) (D : Data p) :
    ((∀ (ρ₀ : Lp ℝ 1 (squareMeasure p)) (f : ℝ → ℝ × ℝ → ℝ),
        Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod (boundaryMeasure p)) →
        ∃! ρ : C(ℝ≥0, Lp ℝ 1 (squareMeasure p)), IsWeakSolution p D ρ₀ f ρ) ∧
      (∃ S : ℝ≥0 → Lp ℝ 1 (squareMeasure p) →L[ℝ] Lp ℝ 1 (squareMeasure p),
        IsGeneratedSemigroup p D S ∧
        (∀ t : ℝ≥0, ‖S t‖ ≤ Real.exp (t * (eLpNorm D.β ∞ (squareMeasure p)).toReal)) ∧
        (∀ (t : ℝ≥0) (V : Lp ℝ 1 (squareMeasure p)), (∀ᵐ z ∂squareMeasure p, 0 ≤ V z) →
          ∀ᵐ z ∂squareMeasure p, 0 ≤ S t V z) ∧
        ∀ (ρ₀ : Lp ℝ 1 (squareMeasure p)) (f : ℝ → ℝ × ℝ → ℝ)
          (ρ ρ' : C(ℝ≥0, Lp ℝ 1 (squareMeasure p))),
          Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod (boundaryMeasure p)) →
          IsWeakSolution p D ρ₀ f ρ → IsWeakSolution p D 0 f ρ' →
          ∀ t : ℝ≥0, ρ t = S t ρ₀ + ρ' t) ∧
      ∀ (ρ₀ : Lp ℝ 1 (squareMeasure p)) (f : ℝ → ℝ × ℝ → ℝ)
        (ρ : C(ℝ≥0, Lp ℝ 1 (squareMeasure p))),
        Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod (boundaryMeasure p)) →
        (∀ᵐ z ∂squareMeasure p, 0 ≤ ρ₀ z) →
        (∀ᵐ q ∂(volume.restrict (Ioi 0)).prod (boundaryMeasure p), 0 ≤ Function.uncurry f q) →
        IsWeakSolution p D ρ₀ f ρ → ∀ t : ℝ≥0, ∀ᵐ z ∂squareMeasure p, 0 ≤ ρ t z) ∧
    (1 < malthusTransform p D 0 →
      (∃! e : ℝ × Lp ℝ 1 (squareMeasure p) × Lp ℝ ∞ (squareMeasure p),
        IsNormalizedEigentriple p D e.1 e.2.1 e.2.2) ∧
      ∀ (r : ℝ) (V : Lp ℝ 1 (squareMeasure p)) (Ψ : Lp ℝ ∞ (squareMeasure p)),
        IsNormalizedEigentriple p D r V Ψ →
        malthusTransform p D r = 1 ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᵐ q ∂(volume.restrict (Ioi 0)).prod (boundaryMeasure p),
          V (p.flow q.1 q.2) = C * D.N q.2 * Real.exp (-(r * q.1)) / p.jacobianAbs q.1 q.2) ∧
        (∀ᵐ q ∂(volume.restrict (Ioi 0)).prod (boundaryMeasure p),
          Ψ (p.flow q.1 q.2) =
            Real.exp (r * q.1) * ∫ s in Ioi q.1, D.β (p.flow s q.2) * Real.exp (-(r * s))) ∧
        ∀ μ : ℝ, 0 < μ → (∀ᵐ z ∂squareMeasure p, μ * Ψ z ≤ D.β z) →
          ∀ ψ : ℝ × ℝ → ℝ, IsBoundaryTrace p Ψ ψ →
          ∀ (ρ₀ : Lp ℝ 1 (squareMeasure p)) (f : ℝ → ℝ × ℝ → ℝ)
            (ρ : C(ℝ≥0, Lp ℝ 1 (squareMeasure p))),
            Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod (boundaryMeasure p)) →
            IsWeakSolution p D ρ₀ f ρ →
            let m : ℝ → ℝ := fun t => ∫ z, ρ₀ z * Ψ z ∂squareMeasure p +
              ∫ s in (0 : ℝ)..t, Real.exp (-(r * s)) * ∫ σ, f s σ * ψ σ ∂boundaryMeasure p
            ∀ t : ℝ, 0 ≤ t →
              ∫ z, |Real.exp (-(r * t)) * ρ t.toNNReal z - m t * V z| * Ψ z ∂squareMeasure p ≤
                Real.exp (-(μ * t)) * (∫ z, |ρ₀ z - m 0 * V z| * Ψ z ∂squareMeasure p +
                  2 * ∫ s in (0 : ℝ)..t, Real.exp (-((r - μ) * s)) *
                    ∫ σ, |f s σ| * ψ σ ∂boundaryMeasure p))

end WantedExt.Biology.CancerGenomics.MetastasisDensityWanted
