/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

/-!
# Reconstruction of early tumour states in a Cahn–Hilliard–reaction–diffusion model

Agosti, Beretta, Cavaterra, Fornoni and Rocca's results on recovering the initial tumour phase
field and nutrient `(φ₀, σ₀)` of the model of
`Domains.Biology.CancerGenomics.CahnHilliardEarlyStates` from the final state
`(φ(T), σ(T))`: backward uniqueness for strong solutions, existence of a minimiser of the
Tikhonov functional over the admissible initial data, and the optimality system (Fréchet
differentiability of the solution map, the adjoint system and the variational inequality).

The solution map `(φ₀, σ₀) ↦ (φ(T), σ(T))` is not a Lean function here. Its statements are
written over all weak solutions with the given data; where the source's hypotheses make weak
solutions unique, these are the source's statements about the map. The minimiser of the Tikhonov
problem minimises over pairs of admissible initial data and weak solutions issued from them.

## References

* A. Agosti, E. Beretta, C. Cavaterra, M. Fornoni and E. Rocca, *Identifying early tumour states
  in a Cahn–Hilliard–reaction–diffusion model*, arXiv:2409.15925 (2024), Theorem 4.4,
  Theorem 5.2, Theorems 5.4–5.6 and Theorem 5.8. Published version: Math. Models Methods Appl.
  Sci. 35 (2025) 2329–2394, <https://doi.org/10.1142/s0218202525500411>.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStatesWanted

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

/-- **Backward uniqueness for strong solutions of the tumour model.** Assume the standing
hypotheses A1–A6 (`StandingAssumptions d`), `F ∈ C⁴(ℝ)`, `P, h ∈ C¹(ℝ)`, the growth bound
`GrowthA5 P q` for some `q ∈ [1, 2]`, and `χ² < 2`. Let `φ₀¹, φ₀²` lie in the Neumann space `W`
(with gradients `Dφ₀¹, Dφ₀²` and Laplacians `Lφ₀¹, Lφ₀²`), let `σ₀¹, σ₀² ∈ H¹(Ω)` (with
gradients `Dσ₀¹, Dσ₀²`), and let `(φᵢ, μᵢ, σᵢ)` be a strong solution with initial data
`(φ₀ⁱ, σ₀ⁱ)` for `i = 1, 2`. If `φ₁ T = φ₂ T` and `σ₁ T = σ₂ T` a.e. in `Ω`, then
`φ₁ t = φ₂ t` and `σ₁ t = σ₂ t` a.e. in `Ω` for every `t ∈ [0, T]`, and in particular
`φ₀¹ = φ₀²` and `σ₀¹ = σ₀²` a.e. in `Ω`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorem 4.4 (with the
strong solutions of Theorem 4.1). -/
public theorem_wanted backward_uniqueness {n : ℕ} (d : Data n) (hA : StandingAssumptions d)
    (hF : ContDiff ℝ 4 d.F) (hP : ContDiff ℝ 1 d.P) (hh : ContDiff ℝ 1 d.h)
    (hq : ∃ q ∈ Icc (1 : ℝ) 2, GrowthA5 d.P q) (hχ : d.χ ^ 2 < 2)
    {φ₀₁ σ₀₁ φ₀₂ σ₀₂ Lφ₀₁ Lφ₀₂ : E n → ℝ} {Dφ₀₁ Dφ₀₂ Dσ₀₁ Dσ₀₂ : Fin n → E n → ℝ}
    (hφ₀₁ : MemNeumannH2 d.Ω φ₀₁ Dφ₀₁ Lφ₀₁) (hσ₀₁ : IsWeakGradient d.Ω σ₀₁ Dσ₀₁)
    (hφ₀₂ : MemNeumannH2 d.Ω φ₀₂ Dφ₀₂ Lφ₀₂) (hσ₀₂ : IsWeakGradient d.Ω σ₀₂ Dσ₀₂)
    {φ₁ μ₁ σ₁ φ₂ μ₂ σ₂ : ℝ → E n → ℝ}
    (h₁ : IsStrongSolution d φ₀₁ σ₀₁ φ₁ μ₁ σ₁) (h₂ : IsStrongSolution d φ₀₂ σ₀₂ φ₂ μ₂ σ₂)
    (hTφ : φ₁ d.T =ᵐ[volume.restrict d.Ω] φ₂ d.T)
    (hTσ : σ₁ d.T =ᵐ[volume.restrict d.Ω] σ₂ d.T) :
    (∀ t ∈ Icc 0 d.T, φ₁ t =ᵐ[volume.restrict d.Ω] φ₂ t ∧ σ₁ t =ᵐ[volume.restrict d.Ω] σ₂ t) ∧
      φ₀₁ =ᵐ[volume.restrict d.Ω] φ₀₂ ∧ σ₀₁ =ᵐ[volume.restrict d.Ω] σ₀₂

/-- **Existence of a Tikhonov reconstruction of early tumour states.** Assume the standing
hypotheses A1–A6 (`StandingAssumptions d`), weights `l₁, l₂, a₂ ≥ 0` and `a₁ > 0`, and
measurements `φm, σm ∈ L²(Ω)`. Then there are admissible initial data `(φ₀, σ₀)` (with gradient
`Dφ₀`) and a weak solution `(φ, μ, σ)` with these data whose Tikhonov functional
`tikhonovCost … φ₀ Dφ₀ σ₀ (φ T) (σ T)` is at most that of every admissible `(ψ₀, ς₀)` (with
gradient `Dψ₀`) and every weak solution `(ψ, ν, ς)` with data `(ψ₀, ς₀)`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorem 5.2. -/
public theorem_wanted exists_tikhonov_minimizer {n : ℕ} (d : Data n)
    (hA : StandingAssumptions d) {l₁ l₂ a₁ a₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (ha₁ : 0 < a₁)
    (ha₂ : 0 ≤ a₂) {φm σm : E n → ℝ}
    (hφm : MemLp φm 2 (volume.restrict d.Ω)) (hσm : MemLp σm 2 (volume.restrict d.Ω)) :
    ∃ (φ₀ : E n → ℝ) (Dφ₀ : Fin n → E n → ℝ) (σ₀ : E n → ℝ) (φ μ σ : ℝ → E n → ℝ),
      IsAdmissible d.Ω φ₀ Dφ₀ σ₀ ∧ IsWeakSolution d φ₀ σ₀ φ μ σ ∧
        ∀ (ψ₀ : E n → ℝ) (Dψ₀ : Fin n → E n → ℝ) (ς₀ : E n → ℝ) (ψ ν ς : ℝ → E n → ℝ),
          IsAdmissible d.Ω ψ₀ Dψ₀ ς₀ → IsWeakSolution d ψ₀ ς₀ ψ ν ς →
            tikhonovCost d.Ω d.F l₁ l₂ a₁ a₂ φm σm φ₀ Dφ₀ σ₀ (φ d.T) (σ d.T) ≤
              tikhonovCost d.Ω d.F l₁ l₂ a₁ a₂ φm σm ψ₀ Dψ₀ ς₀ (ψ d.T) (ς d.T)

/-- **Optimality system for the Tikhonov reconstruction of early tumour states.** Assume the
standing hypotheses A1–A6 (`StandingAssumptions d`), weights `l₁, l₂, a₁, a₂ ≥ 0` not all zero,
measurements `φm, σm ∈ L²(Ω)`, `F ∈ C³(ℝ)` with `SplitConvexA4 F s` for some `s ∈ [2, 4]`, and
`P, h ∈ W^{2,∞}(ℝ)` (`IsW2Infty`). Write `‖(δφ, δσ)‖² = ∫_Ω (δφ² + |Dδφ|² + δσ²)` for
`δφ ∈ H¹(Ω)` with gradient `Dδφ` and `δσ ∈ L²(Ω)`. Then:

1. (Differentiability of the solution map.) For every `φ₀ ∈ H¹(Ω)` (with gradient `Dφ₀`),
   `σ₀ ∈ L²(Ω)` and weak solution `(φ, μ, σ)` with these data: for every increment
   `(δφ, δσ)` the linearised system (`IsLinearizedSolution`) has a solution `(ξ, η, ρ)`, and any
   two solutions agree a.e. (`ξ t`, `ρ t` in `Ω` for every `t ∈ [0, T]`, and `η` in `Q_T`); some
   `C` bounds `∫_Ω (ξ(T)² + ρ(T)²) ≤ C ‖(δφ, δσ)‖²`; and for every `ε > 0` there is `δ > 0` such
   that `‖(δφ, δσ)‖ < δ`, a weak solution `(φ', μ', σ')` with data `(φ₀ + δφ, σ₀ + δσ)` and a
   linearised solution `(ξ, η, ρ)` give
   `(∫_Ω ((φ'(T) - φ(T) - ξ(T))² + (σ'(T) - σ(T) - ρ(T))²))^{1/2} ≤ ε ‖(δφ, δσ)‖`.
   The well-posedness of the linearised system for these increments is cited from Theorem 5.5,
   which uses its solutions for increments in `V × H` under C3–C4, without B1.
2. (Adjoint system.) For every admissible `(φ₀, σ₀)` (with gradient `Dφ₀`) and weak solution
   `(φ, μ, σ)` with these data, the adjoint system (`IsAdjointSolution`) with final data
   `l₁ (φ(T) - φm)`, `l₂ (σ(T) - σm)` has a solution `(p, q, r)`, and any two solutions agree a.e.
   (`p t`, `r t` in `Ω` for every `t ∈ [0, T]`, and `q` in `Q_T`).
3. (Variational inequality.) If admissible `(φ₀, σ₀)` (with gradient `Dφ₀`) and a weak solution
   `(φ, μ, σ)` with these data have Tikhonov functional at most that of every admissible
   `(ψ₀, ς₀)` and every weak solution with data `(ψ₀, ς₀)`, and `(p, q, r)` solves the adjoint
   system for `(φ, μ, σ)`, then for every admissible `(ψ₀, ς₀)` (with gradient `Dψ₀`)
   `∫_Ω (p(0) (ψ₀ - φ₀) + a₁ (F'(φ₀) (ψ₀ - φ₀) + Dφ₀ · (Dψ₀ - Dφ₀)) +`
   `(r(0) + a₂ σ₀) (ς₀ - σ₀)) ≥ 0`.

Source: Agosti, Beretta, Cavaterra, Fornoni and Rocca, arXiv:2409.15925, Theorems 5.4, 5.5, 5.6
and 5.8. -/
public theorem_wanted tikhonov_optimality_system {n : ℕ} (d : Data n)
    (hA : StandingAssumptions d) {l₁ l₂ a₁ a₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hne : l₁ ≠ 0 ∨ l₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0) {φm σm : E n → ℝ}
    (hφm : MemLp φm 2 (volume.restrict d.Ω)) (hσm : MemLp σm 2 (volume.restrict d.Ω))
    (hF : ContDiff ℝ 3 d.F) (hs : ∃ s ∈ Icc (2 : ℝ) 4, SplitConvexA4 d.F s)
    (hP : IsW2Infty d.P) (hh : IsW2Infty d.h) :
    (∀ (φ₀ : E n → ℝ) (Dφ₀ : Fin n → E n → ℝ) (σ₀ : E n → ℝ) (φ μ σ : ℝ → E n → ℝ),
      IsWeakGradient d.Ω φ₀ Dφ₀ → MemLp σ₀ 2 (volume.restrict d.Ω) →
      IsWeakSolution d φ₀ σ₀ φ μ σ →
      (∀ (δφ : E n → ℝ) (Dδφ : Fin n → E n → ℝ) (δσ : E n → ℝ),
        IsWeakGradient d.Ω δφ Dδφ → MemLp δσ 2 (volume.restrict d.Ω) →
        (∃ ξ η ρ : ℝ → E n → ℝ, IsLinearizedSolution d φ μ σ δφ δσ ξ η ρ) ∧
        ∀ ξ η ρ ξ' η' ρ' : ℝ → E n → ℝ, IsLinearizedSolution d φ μ σ δφ δσ ξ η ρ →
          IsLinearizedSolution d φ μ σ δφ δσ ξ' η' ρ' →
          (∀ t ∈ Icc 0 d.T,
            ξ t =ᵐ[volume.restrict d.Ω] ξ' t ∧ ρ t =ᵐ[volume.restrict d.Ω] ρ' t) ∧
          ∀ᵐ z ∂(volume.restrict (Ioo 0 d.T ×ˢ d.Ω)), η z.1 z.2 = η' z.1 z.2) ∧
      (∃ C : ℝ, ∀ (δφ : E n → ℝ) (Dδφ : Fin n → E n → ℝ) (δσ : E n → ℝ)
        (ξ η ρ : ℝ → E n → ℝ),
        IsWeakGradient d.Ω δφ Dδφ → MemLp δσ 2 (volume.restrict d.Ω) →
        IsLinearizedSolution d φ μ σ δφ δσ ξ η ρ →
        ∫ x in d.Ω, (ξ d.T x ^ 2 + ρ d.T x ^ 2) ≤
          C * ∫ x in d.Ω, (δφ x ^ 2 + (∑ i, Dδφ i x ^ 2) + δσ x ^ 2)) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (δφ : E n → ℝ) (Dδφ : Fin n → E n → ℝ) (δσ : E n → ℝ)
        (φ' μ' σ' ξ η ρ : ℝ → E n → ℝ),
        IsWeakGradient d.Ω δφ Dδφ → MemLp δσ 2 (volume.restrict d.Ω) →
        ∫ x in d.Ω, (δφ x ^ 2 + (∑ i, Dδφ i x ^ 2) + δσ x ^ 2) < δ ^ 2 →
        IsWeakSolution d (φ₀ + δφ) (σ₀ + δσ) φ' μ' σ' →
        IsLinearizedSolution d φ μ σ δφ δσ ξ η ρ →
        √(∫ x in d.Ω, ((φ' d.T x - φ d.T x - ξ d.T x) ^ 2 +
            (σ' d.T x - σ d.T x - ρ d.T x) ^ 2)) ≤
          ε * √(∫ x in d.Ω, (δφ x ^ 2 + (∑ i, Dδφ i x ^ 2) + δσ x ^ 2))) ∧
    (∀ (φ₀ : E n → ℝ) (Dφ₀ : Fin n → E n → ℝ) (σ₀ : E n → ℝ) (φ μ σ : ℝ → E n → ℝ),
      IsAdmissible d.Ω φ₀ Dφ₀ σ₀ → IsWeakSolution d φ₀ σ₀ φ μ σ →
      (∃ p q r : ℝ → E n → ℝ, IsAdjointSolution d l₁ l₂ φm σm φ μ σ p q r) ∧
      ∀ p q r p' q' r' : ℝ → E n → ℝ, IsAdjointSolution d l₁ l₂ φm σm φ μ σ p q r →
        IsAdjointSolution d l₁ l₂ φm σm φ μ σ p' q' r' →
        (∀ t ∈ Icc 0 d.T,
          p t =ᵐ[volume.restrict d.Ω] p' t ∧ r t =ᵐ[volume.restrict d.Ω] r' t) ∧
        ∀ᵐ z ∂(volume.restrict (Ioo 0 d.T ×ˢ d.Ω)), q z.1 z.2 = q' z.1 z.2) ∧
    ∀ (φ₀ : E n → ℝ) (Dφ₀ : Fin n → E n → ℝ) (σ₀ : E n → ℝ) (φ μ σ p q r : ℝ → E n → ℝ),
      IsAdmissible d.Ω φ₀ Dφ₀ σ₀ → IsWeakSolution d φ₀ σ₀ φ μ σ →
      (∀ (ψ₀ : E n → ℝ) (Dψ₀ : Fin n → E n → ℝ) (ς₀ : E n → ℝ) (ψ ν ς : ℝ → E n → ℝ),
        IsAdmissible d.Ω ψ₀ Dψ₀ ς₀ → IsWeakSolution d ψ₀ ς₀ ψ ν ς →
          tikhonovCost d.Ω d.F l₁ l₂ a₁ a₂ φm σm φ₀ Dφ₀ σ₀ (φ d.T) (σ d.T) ≤
            tikhonovCost d.Ω d.F l₁ l₂ a₁ a₂ φm σm ψ₀ Dψ₀ ς₀ (ψ d.T) (ς d.T)) →
      IsAdjointSolution d l₁ l₂ φm σm φ μ σ p q r →
      ∀ (ψ₀ : E n → ℝ) (Dψ₀ : Fin n → E n → ℝ) (ς₀ : E n → ℝ), IsAdmissible d.Ω ψ₀ Dψ₀ ς₀ →
        0 ≤ ∫ x in d.Ω, (p 0 x * (ψ₀ x - φ₀ x) +
          a₁ * (deriv d.F (φ₀ x) * (ψ₀ x - φ₀ x) + ∑ i, Dφ₀ i x * (Dψ₀ i x - Dφ₀ i x)) +
          (r 0 x + a₂ * σ₀ x) * (ς₀ x - σ₀ x))

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStatesWanted
