/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

/-!
# Well-posedness and optimal therapy for a non-local Cahn–Hilliard tumour model

Fornoni's theorems on the non-local Cahn–Hilliard tumour model of
`Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy`: local maximal `Lᵖ_ρ` regularity
with a blow-up alternative (Theorem 3.10), boundedness and Hölder continuity of weak solutions
(Propositions 4.1, 4.4, 4.5), global maximal regularity (Theorem 4.7), strong well-posedness and
Lipschitz dependence on the data (Theorems 4.8 and 4.11), existence of an optimal therapy
(Theorem 5.2), Fréchet differentiability of the control-to-state map (Theorems 5.3 and 5.5),
well-posedness of the adjoint system (Theorem 5.7) and the first-order variational inequality
(Theorem 5.9). Its explicit projection form is proved in the model's module
(`ControlProblem.optimalityVI_iff_projection`).

Throughout, `Ω = {ρΩ < 0}` is a bounded connected `C²` domain of `ℝᴺ`, `N ∈ {2, 3}`, and
`T > 0`. Solutions are encoded variationally (`Model.IsStateSolution`), with the Neumann
conditions entering through test functions that need not vanish on `∂Ω`; the regularity classes
then make them the source's strong and maximal solutions. A constant "depending only on the
data" is quantified before the solutions it bounds.

## References

* M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour
  growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Theorems
  3.10, 4.7, 4.8, 4.11, 5.2, 5.3, 5.5, 5.7, 5.9 and Propositions 4.1, 4.4, 4.5.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted

local notation "ℝ^" N:max => EuclideanSpace ℝ (Fin N)

variable {N : ℕ}

/-- **Local maximal regularity with a blow-up alternative** (Fornoni, Theorem 3.10). Assume
`N ∈ {2, 3}`, `Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7
(`Model.StandingHypotheses`), B1 (`J ∈ W^{2,1}_loc` or admissible), B2 (`F ∈ C⁴`), B3–B4
(`P, h ∈ C¹`), controls `u, v ∈ L^∞(Q_T)` (B5), exponents `p > N + 2`,
`1/2 + (N + 2)/(2p) < ρ ≤ 1`, `s = 2(ρ - 1/p)`, and initial data `(φ₀, σ₀) ∈ M^{s,p}` with
gradients `Gφ₀, Gσ₀` (B6, `Model.IsCompatibleWsp`). Then there is a time `t⁺ ∈ (0, T]` and a
maximal regular solution `(φ, σ)` on `[0, t⁺)` (`Model.IsMaxRegSolution`, with `μ` given by the
chemical potential); every maximal regular solution on some `[0, τ)`, `0 < τ ≤ T`, has `τ ≤ t⁺`
and agrees with `(φ, σ)` a.e. on `Q_τ`; and either `t⁺ = T`, or `t⁺ < T` and
`‖φ(t)‖_{W^{s,p}} + ‖σ(t)‖_{W^{s,p}} → ∞` as `t → t⁺⁻`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 3.10. -/
public theorem_wanted exists_unique_maximal_regular_solution (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hB34 : M.B34) {p ρ s : ℝ}
    (hp : (N : ℝ) + 2 < p) (hρ₁ : 1 / 2 + ((N : ℝ) + 2) / (2 * p) < ρ) (hρ₂ : ρ ≤ 1)
    (hs : s = 2 * (ρ - 1 / p)) {u v : ℝ → (ℝ^N) → ℝ}
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N} (h₀ : M.IsCompatibleWsp ρΩ s p φ₀ σ₀ Gφ₀ Gσ₀) :
    ∃ tplus : ℝ, 0 < tplus ∧ tplus ≤ M.T ∧ ∃ φ σ : SpaceTimeField N,
      M.IsMaxRegSolution ρΩ p ρ s tplus u v φ₀ σ₀ φ σ ∧
      (∀ τ : ℝ, 0 < τ → τ ≤ M.T → ∀ φ' σ' : SpaceTimeField N,
        M.IsMaxRegSolution ρΩ p ρ s τ u v φ₀ σ₀ φ' σ' → τ ≤ tplus ∧
          ∀ᵐ z ∂(cylinder M.Ω τ), φ'.val z.1 z.2 = φ.val z.1 z.2 ∧ σ'.val z.1 z.2 = σ.val z.1 z.2) ∧
      (tplus = M.T ∨ (tplus < M.T ∧ Tendsto (fun t => wspNorm s p M.Ω (φ.val t) (φ.grad t) +
        wspNorm s p M.Ω (σ.val t) (σ.grad t)) (𝓝[<] tplus) (𝓝 ⊤)))

/-- **Boundedness and Hölder continuity of weak solutions** (Fornoni, Propositions 4.1, 4.4 and
4.5). Assume `N ∈ {2, 3}`, `Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`,
hypotheses A1–A7, B7 (`P` bounded), no chemotaxis (`χ = 0`), controls `u, v ∈ L^∞(Q_T)` and
initial data `φ₀, σ₀ ∈ L^∞(Ω)` (so A8 and A9 hold). Then there is `C₀` with `|φ| ≤ C₀` and
`|σ| ≤ C₀` a.e. on `Q_T` for every weak solution `(φ, μ, σ)` on `(0, T)`
(`Model.IsWeakSolution`); and for every `δ ∈ (0, T)` there are `C` and `β ∈ (0, 1)` such that
every weak solution agrees a.e. on `Q_T` with functions `φ', σ'` satisfying
`|φ'(t, x) - φ'(s, y)| + |σ'(t, x) - σ'(s, y)| ≤ C (‖x - y‖^β + |t - s|^{β/2})` for all
`t, s ∈ [δ, T]` and `x, y ∈ Ω̄`. The Hölder estimate is stated away from `t = 0`, since
`L^∞` initial data need not be continuous.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Propositions 4.1, 4.4 and 4.5. -/
public theorem_wanted weak_solution_bounded_holder (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB7 : M.B7) (hχ : M.χ = 0) {u v : ℝ → (ℝ^N) → ℝ}
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    {φ₀ σ₀ : (ℝ^N) → ℝ} (hφ₀ : MemLp φ₀ ⊤ (volume.restrict M.Ω))
    (hσ₀ : MemLp σ₀ ⊤ (volume.restrict M.Ω)) :
    (∃ C₀ : ℝ, ∀ (φ μ σ : ℝ → (ℝ^N) → ℝ) (Dφ Dμ Dσ : ℝ → (ℝ^N) → ℝ^N),
      M.IsWeakSolution u v φ₀ σ₀ φ μ σ Dφ Dμ Dσ →
      ∀ᵐ z ∂(cylinder M.Ω M.T), |φ z.1 z.2| ≤ C₀ ∧ |σ z.1 z.2| ≤ C₀) ∧
    ∀ δ : ℝ, 0 < δ → δ < M.T → ∃ C β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (φ μ σ : ℝ → (ℝ^N) → ℝ) (Dφ Dμ Dσ : ℝ → (ℝ^N) → ℝ^N),
      M.IsWeakSolution u v φ₀ σ₀ φ μ σ Dφ Dμ Dσ →
      ∃ φ' σ' : ℝ → (ℝ^N) → ℝ,
        (∀ᵐ z ∂(cylinder M.Ω M.T), φ' z.1 z.2 = φ z.1 z.2 ∧ σ' z.1 z.2 = σ z.1 z.2) ∧
        ∀ t ∈ Icc δ M.T, ∀ s ∈ Icc δ M.T, ∀ x ∈ closure M.Ω, ∀ y ∈ closure M.Ω,
          |φ' t x - φ' s y| + |σ' t x - σ' s y| ≤ C * (‖x - y‖ ^ β + |t - s| ^ (β / 2))

/-- **Global maximal regularity** (Fornoni, Theorem 4.7). Assume `N ∈ {2, 3}`,
`Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, B3–B4,
B7, no chemotaxis (`χ = 0`), controls `u, v ∈ L^∞(Q_T)`, `p > N + 2`, `s = 2 - 2/p`, and initial
data `(φ₀, σ₀) ∈ M^{s,p}` with gradients `Gφ₀, Gσ₀`. Then the maximal regular solution with
`ρ = 1` exists on all of `[0, T)`: there is a maximal regular solution `(φ, σ)` on `[0, T)`
(`Model.IsMaxRegSolution` with `τ = T`), so its maximal time is `t⁺ = T`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 4.7. -/
public theorem_wanted maximal_regular_solution_global (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hB34 : M.B34) (hB7 : M.B7)
    (hχ : M.χ = 0) {p s : ℝ} (hp : (N : ℝ) + 2 < p) (hs : s = 2 - 2 / p)
    {u v : ℝ → (ℝ^N) → ℝ} (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T))
    (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T)) {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N}
    (h₀ : M.IsCompatibleWsp ρΩ s p φ₀ σ₀ Gφ₀ Gσ₀) :
    ∃ φ σ : SpaceTimeField N, M.IsMaxRegSolution ρΩ p 1 s M.T u v φ₀ σ₀ φ σ

/-- **Strong well-posedness** (Fornoni, Theorem 4.8). Assume `N ∈ {2, 3}`, `Ω = {ρΩ < 0}` is a
bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, B3–B4, B7, no chemotaxis
(`χ = 0`), and compatible initial data `φ₀, σ₀ ∈ H²(Ω)` (condition (4.12),
`Model.IsCompatibleH2`, with fields `Gφ₀, Hφ₀, Gσ₀, Hσ₀`). Then for all controls
`u, v ∈ L^∞(Q_T)` (B5):
1. if moreover `(φ₀, σ₀) ∈ M^{5/3,6}` with gradients `Gφ₀, Gσ₀` (`Model.IsCompatibleWsp` with
   `s = 2 - 2/6`, the initial trace space of the strong class), a strong solution `(φ, μ, σ)`
   exists (`Model.IsStrongSolution`: the state system with
   `φ, μ, σ ∈ W^{1,6}(0,T; L⁶) ∩ C⁰([0,T]; W^{1,6}) ∩ L⁶(0,T; W^{2,6}) ∩ C⁰(Q̄_T)`);
2. any two strong solutions agree a.e. on `Q_T`;
3. for every `R` there is `K` bounding the sum of the strong norms of `φ, μ, σ` by `K` for every
   strong solution with `‖u‖_{L^∞(Q_T)}, ‖v‖_{L^∞(Q_T)} ≤ R`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 4.8 and estimate (4.13). -/
public theorem_wanted exists_unique_strong_solution (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hB34 : M.B34) (hB7 : M.B7)
    (hχ : M.χ = 0) {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N}
    {Hφ₀ Hσ₀ : (ℝ^N) → (ℝ^N) → ℝ^N} (h₀ : M.IsCompatibleH2 φ₀ σ₀ Gφ₀ Hφ₀ Gσ₀ Hσ₀) :
    (M.IsCompatibleWsp ρΩ (5 / 3) 6 φ₀ σ₀ Gφ₀ Gσ₀ →
      ∀ u v : ℝ → (ℝ^N) → ℝ, MemLp (uncurry u) ⊤ (cylinder M.Ω M.T) →
      MemLp (uncurry v) ⊤ (cylinder M.Ω M.T) →
      ∃ φ μ σ : SpaceTimeField N, M.IsStrongSolution u v φ₀ σ₀ φ μ σ) ∧
    (∀ (u v : ℝ → (ℝ^N) → ℝ) (φ μ σ φ' μ' σ' : SpaceTimeField N),
      MemLp (uncurry u) ⊤ (cylinder M.Ω M.T) → MemLp (uncurry v) ⊤ (cylinder M.Ω M.T) →
      M.IsStrongSolution u v φ₀ σ₀ φ μ σ → M.IsStrongSolution u v φ₀ σ₀ φ' μ' σ' →
      ∀ᵐ z ∂(cylinder M.Ω M.T), φ.val z.1 z.2 = φ'.val z.1 z.2 ∧
        μ.val z.1 z.2 = μ'.val z.1 z.2 ∧ σ.val z.1 z.2 = σ'.val z.1 z.2) ∧
    ∀ R : ℝ, ∃ K : ℝ, ∀ (u v : ℝ → (ℝ^N) → ℝ) (φ μ σ : SpaceTimeField N),
      eLpNorm (uncurry u) ⊤ (cylinder M.Ω M.T) ≤ ENNReal.ofReal R →
      eLpNorm (uncurry v) ⊤ (cylinder M.Ω M.T) ≤ ENNReal.ofReal R →
      M.IsStrongSolution u v φ₀ σ₀ φ μ σ →
      strongNorm M.Ω M.T 6 φ + strongNorm M.Ω M.T 6 μ + strongNorm M.Ω M.T 6 σ ≤ ENNReal.ofReal K

/-- **Lipschitz dependence of strong solutions on the data** (Fornoni, Theorem 4.11). Assume
`N ∈ {2, 3}`, `Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1,
B2, B3–B4, B7 and no chemotaxis (`χ = 0`). Then for every `R` there is `K` such that for any two
data sets `(uₖ, vₖ, φ₀ₖ, σ₀ₖ)`, `k = 1, 2`, with `uₖ, vₖ ∈ L^∞(Q_T)` of `L^∞` norm at most `R`,
compatible `H²` initial data (condition (4.12)) with fields `(Gφₖ, Hφₖ)`, `(Gσₖ, Hσₖ)` of `H²`
norm (`h2Norm`) at most `R` and of `W^{5/3,6}` norm (`wspNorm`, with the gradients `Gφₖ, Gσₖ`)
at most `R`, and any strong solutions `(φₖ, μₖ, σₖ)`:
`‖φ₁ - φ₂‖_𝒴 + ‖μ₁ - μ₂‖_𝒴 + ‖σ₁ - σ₂‖_𝒴 ≤ K (‖u₁ - u₂‖_{L²(Q_T)} + ‖v₁ - v₂‖_{L²(Q_T)} +
‖φ₀₁ - φ₀₂‖_{H¹(Ω)} + ‖σ₀₁ - σ₀₂‖_{H¹(Ω)})`, where `‖·‖_𝒴` is the norm of
`H¹(0,T; L²) ∩ L^∞(0,T; H¹) ∩ L²(0,T; H²)` (`yNorm`) and `‖f‖_{H¹} = ‖f‖_{L²} + ‖∇f‖_{L²}`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 4.11 and estimate (4.14). -/
public theorem_wanted strong_solution_lipschitz (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hB34 : M.B34) (hB7 : M.B7)
    (hχ : M.χ = 0) :
    ∀ R : ℝ, ∃ K : ℝ, ∀ (u₁ v₁ u₂ v₂ : ℝ → (ℝ^N) → ℝ) (φ₀₁ σ₀₁ φ₀₂ σ₀₂ : (ℝ^N) → ℝ)
      (Gφ₁ Gσ₁ Gφ₂ Gσ₂ : (ℝ^N) → ℝ^N) (Hφ₁ Hσ₁ Hφ₂ Hσ₂ : (ℝ^N) → (ℝ^N) → ℝ^N)
      (φ₁ μ₁ σ₁ φ₂ μ₂ σ₂ : SpaceTimeField N),
      MemLp (uncurry u₁) ⊤ (cylinder M.Ω M.T) → MemLp (uncurry v₁) ⊤ (cylinder M.Ω M.T) →
      MemLp (uncurry u₂) ⊤ (cylinder M.Ω M.T) → MemLp (uncurry v₂) ⊤ (cylinder M.Ω M.T) →
      eLpNorm (uncurry u₁) ⊤ (cylinder M.Ω M.T) ≤ ENNReal.ofReal R →
      eLpNorm (uncurry v₁) ⊤ (cylinder M.Ω M.T) ≤ ENNReal.ofReal R →
      eLpNorm (uncurry u₂) ⊤ (cylinder M.Ω M.T) ≤ ENNReal.ofReal R →
      eLpNorm (uncurry v₂) ⊤ (cylinder M.Ω M.T) ≤ ENNReal.ofReal R →
      M.IsCompatibleH2 φ₀₁ σ₀₁ Gφ₁ Hφ₁ Gσ₁ Hσ₁ → M.IsCompatibleH2 φ₀₂ σ₀₂ Gφ₂ Hφ₂ Gσ₂ Hσ₂ →
      h2Norm M.Ω φ₀₁ Gφ₁ Hφ₁ ≤ ENNReal.ofReal R → h2Norm M.Ω σ₀₁ Gσ₁ Hσ₁ ≤ ENNReal.ofReal R →
      h2Norm M.Ω φ₀₂ Gφ₂ Hφ₂ ≤ ENNReal.ofReal R → h2Norm M.Ω σ₀₂ Gσ₂ Hσ₂ ≤ ENNReal.ofReal R →
      wspNorm (5 / 3) 6 M.Ω φ₀₁ Gφ₁ ≤ ENNReal.ofReal R →
      wspNorm (5 / 3) 6 M.Ω σ₀₁ Gσ₁ ≤ ENNReal.ofReal R →
      wspNorm (5 / 3) 6 M.Ω φ₀₂ Gφ₂ ≤ ENNReal.ofReal R →
      wspNorm (5 / 3) 6 M.Ω σ₀₂ Gσ₂ ≤ ENNReal.ofReal R →
      M.IsStrongSolution u₁ v₁ φ₀₁ σ₀₁ φ₁ μ₁ σ₁ → M.IsStrongSolution u₂ v₂ φ₀₂ σ₀₂ φ₂ μ₂ σ₂ →
      yNorm M.Ω M.T (φ₁.sub φ₂) + yNorm M.Ω M.T (μ₁.sub μ₂) + yNorm M.Ω M.T (σ₁.sub σ₂) ≤
        ENNReal.ofReal K * (eLpNorm (uncurry (u₁ - u₂)) 2 (cylinder M.Ω M.T) +
          eLpNorm (uncurry (v₁ - v₂)) 2 (cylinder M.Ω M.T) +
          eLpNorm (φ₀₁ - φ₀₂) 2 (volume.restrict M.Ω) +
          eLpNorm (Gφ₁ - Gφ₂) 2 (volume.restrict M.Ω) +
          eLpNorm (σ₀₁ - σ₀₂) 2 (volume.restrict M.Ω) +
          eLpNorm (Gσ₁ - Gσ₂) 2 (volume.restrict M.Ω))

/-- **Existence of an optimal therapy** (Fornoni, Theorem 5.2). Assume `N ∈ {2, 3}`,
`Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, no
chemotaxis (`χ = 0`), C1 (nonnegative weights, not all zero), C2 (`L²` targets), C3 (`L^∞` box
bounds with `u_min ≤ u_max`, `v_min ≤ v_max`), C4 (`P, h ∈ C² ∩ L^∞`) and C5 (compatible `H²`
initial data `φ₀, σ₀` with fields `Gφ₀, Hφ₀, Gσ₀, Hσ₀`), and assume moreover
`(φ₀, σ₀) ∈ M^{5/3,6}` with gradients `Gφ₀, Gσ₀` (`Model.IsCompatibleWsp` with `s = 2 - 2/6`, the
initial trace space of the strong class). Then problem (CP) has an optimal control:
`(ū, v̄) ∈ 𝒰_ad × 𝒱_ad` with a strong solution `(φ̄, μ̄, σ̄)` such that
`𝒥(φ̄, σ̄, ū, v̄) ≤ 𝒥(φ, σ, u, v)` for every admissible `(u, v)` and strong solution `(φ, μ, σ)`
for it (`ControlProblem.IsOptimalControl`).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 5.2. -/
public theorem_wanted exists_optimal_control (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hχ : M.χ = 0)
    (C : ControlProblem N) (hC1 : C.C1) (hC2 : C.C2 M) (hC3 : C.C3 M) (hC4 : M.C4)
    {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N} {Hφ₀ Hσ₀ : (ℝ^N) → (ℝ^N) → ℝ^N}
    (hC5 : M.IsCompatibleH2 φ₀ σ₀ Gφ₀ Hφ₀ Gσ₀ Hσ₀)
    (hW : M.IsCompatibleWsp ρΩ (5 / 3) 6 φ₀ σ₀ Gφ₀ Gσ₀) :
    ∃ (ub vb : ℝ → (ℝ^N) → ℝ) (φb μb σb : SpaceTimeField N),
      C.IsOptimalControl M φ₀ σ₀ ub vb φb μb σb

/-- **Fréchet differentiability of the control-to-state map** (Fornoni, Theorems 5.3 and 5.5).
Assume `N ∈ {2, 3}`, `Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses
A1–A7, B1, B2, no chemotaxis (`χ = 0`), C4, C5 (compatible `H²` initial data `φ₀, σ₀` with
fields), and let `(ū, v̄) ∈ L^∞(Q_T)²` with `‖ū‖_{L^∞}, ‖v̄‖_{L^∞} < R` and strong solution
`(φ̄, μ̄, σ̄)`. Then:
1. for all `du, dv ∈ L²(Q_T)` the linearised system (`Model.IsLinearizedSolution`) has a weak
   solution `(ξ, η, ϱ)`, and
2. any two such solutions agree a.e. on `Q_T`;
3. some `K` has `‖ξ‖_W + ‖η‖_{L^∞(L²) ∩ L²(H¹)} + ‖ϱ‖_W ≤ K (‖du‖_{L²(Q_T)} + ‖dv‖_{L²(Q_T)})` for
   all of them (`weakNorm`, `linftyL2Norm`);
4. for every `ε > 0` there is `δ > 0` such that for `du, dv ∈ L^∞(Q_T)` with
   `‖ū + du‖_{L^∞}, ‖v̄ + dv‖_{L^∞} < R` and `‖du‖_{L²(Q_T)} + ‖dv‖_{L²(Q_T)} < δ`, every strong
   solution `(φ, μ, σ)` for `(ū + du, v̄ + dv)` and the linearised solution `(ξ, η, ϱ)` for
   `(du, dv)` satisfy `‖φ - φ̄ - ξ‖_W + ‖μ - μ̄ - η‖_{L^∞(L²) ∩ L²(H¹)} + ‖σ - σ̄ - ϱ‖_W ≤
   ε (‖du‖_{L²(Q_T)} + ‖dv‖_{L²(Q_T)})`, with `‖·‖_W` the norm of
   `H¹(0,T; H¹(Ω)*) ∩ C⁰([0,T]; L²) ∩ L²(0,T; H¹)`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorems 5.3 and 5.5. -/
public theorem_wanted controlToState_frechet (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hχ : M.χ = 0) (hC4 : M.C4)
    {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N} {Hφ₀ Hσ₀ : (ℝ^N) → (ℝ^N) → ℝ^N}
    (hC5 : M.IsCompatibleH2 φ₀ σ₀ Gφ₀ Hφ₀ Gσ₀ Hσ₀) {R : ℝ} {ub vb : ℝ → (ℝ^N) → ℝ}
    (hub : MemLp (uncurry ub) ⊤ (cylinder M.Ω M.T)) (hvb : MemLp (uncurry vb) ⊤ (cylinder M.Ω M.T))
    (hubR : eLpNorm (uncurry ub) ⊤ (cylinder M.Ω M.T) < ENNReal.ofReal R)
    (hvbR : eLpNorm (uncurry vb) ⊤ (cylinder M.Ω M.T) < ENNReal.ofReal R)
    {φb μb σb : SpaceTimeField N} (hS : M.IsStrongSolution ub vb φ₀ σ₀ φb μb σb) :
    (∀ du dv : ℝ → (ℝ^N) → ℝ, MemLp (uncurry du) 2 (cylinder M.Ω M.T) →
      MemLp (uncurry dv) 2 (cylinder M.Ω M.T) →
      ∃ (ξ η ϱ : ℝ → (ℝ^N) → ℝ) (Dξ Dη Dϱ : ℝ → (ℝ^N) → ℝ^N),
        M.IsLinearizedSolution ub φb.val μb.val σb.val du dv ξ η ϱ Dξ Dη Dϱ) ∧
    (∀ (du dv ξ η ϱ ξ' η' ϱ' : ℝ → (ℝ^N) → ℝ) (Dξ Dη Dϱ Dξ' Dη' Dϱ' : ℝ → (ℝ^N) → ℝ^N),
      MemLp (uncurry du) 2 (cylinder M.Ω M.T) → MemLp (uncurry dv) 2 (cylinder M.Ω M.T) →
      M.IsLinearizedSolution ub φb.val μb.val σb.val du dv ξ η ϱ Dξ Dη Dϱ →
      M.IsLinearizedSolution ub φb.val μb.val σb.val du dv ξ' η' ϱ' Dξ' Dη' Dϱ' →
      ∀ᵐ z ∂(cylinder M.Ω M.T), ξ z.1 z.2 = ξ' z.1 z.2 ∧ η z.1 z.2 = η' z.1 z.2 ∧
        ϱ z.1 z.2 = ϱ' z.1 z.2) ∧
    (∃ K : ℝ, ∀ (du dv ξ η ϱ : ℝ → (ℝ^N) → ℝ) (Dξ Dη Dϱ : ℝ → (ℝ^N) → ℝ^N),
      MemLp (uncurry du) 2 (cylinder M.Ω M.T) → MemLp (uncurry dv) 2 (cylinder M.Ω M.T) →
      M.IsLinearizedSolution ub φb.val μb.val σb.val du dv ξ η ϱ Dξ Dη Dϱ →
      weakNorm M.Ω M.T ξ Dξ + linftyL2Norm M.Ω M.T η Dη + weakNorm M.Ω M.T ϱ Dϱ ≤
        ENNReal.ofReal K * (eLpNorm (uncurry du) 2 (cylinder M.Ω M.T) +
          eLpNorm (uncurry dv) 2 (cylinder M.Ω M.T))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (du dv : ℝ → (ℝ^N) → ℝ) (φ μ σ : SpaceTimeField N)
      (ξ η ϱ : ℝ → (ℝ^N) → ℝ) (Dξ Dη Dϱ : ℝ → (ℝ^N) → ℝ^N),
      MemLp (uncurry du) ⊤ (cylinder M.Ω M.T) → MemLp (uncurry dv) ⊤ (cylinder M.Ω M.T) →
      eLpNorm (uncurry (ub + du)) ⊤ (cylinder M.Ω M.T) < ENNReal.ofReal R →
      eLpNorm (uncurry (vb + dv)) ⊤ (cylinder M.Ω M.T) < ENNReal.ofReal R →
      eLpNorm (uncurry du) 2 (cylinder M.Ω M.T) + eLpNorm (uncurry dv) 2 (cylinder M.Ω M.T) <
        ENNReal.ofReal δ →
      M.IsStrongSolution (ub + du) (vb + dv) φ₀ σ₀ φ μ σ →
      M.IsLinearizedSolution ub φb.val μb.val σb.val du dv ξ η ϱ Dξ Dη Dϱ →
      weakNorm M.Ω M.T (φ.val - φb.val - ξ) (φ.grad - φb.grad - Dξ) +
          linftyL2Norm M.Ω M.T (μ.val - μb.val - η) (μ.grad - μb.grad - Dη) +
          weakNorm M.Ω M.T (σ.val - σb.val - ϱ) (σ.grad - σb.grad - Dϱ) ≤
        ENNReal.ofReal ε * (eLpNorm (uncurry du) 2 (cylinder M.Ω M.T) +
          eLpNorm (uncurry dv) 2 (cylinder M.Ω M.T))

/-- **Well-posedness of the adjoint system** (Fornoni, Theorem 5.7). Assume `N ∈ {2, 3}`,
`Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, no
chemotaxis (`χ = 0`), C1–C4, C5 (compatible `H²` initial data with fields), and let
`(ū, v̄) ∈ 𝒰_ad × 𝒱_ad` with strong solution `(φ̄, μ̄, σ̄)`. Then the backward adjoint system
(`ControlProblem.IsAdjointSolution`) has a weak solution `(p, r)`, and any two weak solutions
agree a.e. on `Q_T`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 5.7. -/
public theorem_wanted exists_unique_adjoint (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hχ : M.χ = 0)
    (C : ControlProblem N) (hC1 : C.C1) (hC2 : C.C2 M) (hC3 : C.C3 M) (hC4 : M.C4)
    {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N} {Hφ₀ Hσ₀ : (ℝ^N) → (ℝ^N) → ℝ^N}
    (hC5 : M.IsCompatibleH2 φ₀ σ₀ Gφ₀ Hφ₀ Gσ₀ Hσ₀) {ub vb : ℝ → (ℝ^N) → ℝ}
    (hub : ub ∈ C.Uad M) (hvb : vb ∈ C.Vad M) {φb μb σb : SpaceTimeField N}
    (hS : M.IsStrongSolution ub vb φ₀ σ₀ φb μb σb) :
    (∃ (p r : ℝ → (ℝ^N) → ℝ) (Dp Dr : ℝ → (ℝ^N) → ℝ^N),
      C.IsAdjointSolution M ub φb.val μb.val σb.val p r Dp Dr) ∧
    ∀ (p r p' r' : ℝ → (ℝ^N) → ℝ) (Dp Dr Dp' Dr' : ℝ → (ℝ^N) → ℝ^N),
      C.IsAdjointSolution M ub φb.val μb.val σb.val p r Dp Dr →
      C.IsAdjointSolution M ub φb.val μb.val σb.val p' r' Dp' Dr' →
      ∀ᵐ z ∂(cylinder M.Ω M.T), p z.1 z.2 = p' z.1 z.2 ∧ r z.1 z.2 = r' z.1 z.2

/-- **First-order necessary optimality condition** (Fornoni, Theorem 5.9). Assume `N ∈ {2, 3}`,
`Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, no
chemotaxis (`χ = 0`), C1–C4, C5 (compatible `H²` initial data with fields), let `(ū, v̄)` be an
optimal control of (CP) with optimal state `(φ̄, μ̄, σ̄)` (`ControlProblem.IsOptimalControl`), and
let `(p, r)` be a weak solution of the adjoint system around it. Then for every
`(u, v) ∈ 𝒰_ad × 𝒱_ad`,
`∫_{Q_T} (-h(φ̄) p + α_u ū)(u - ū) + ∫_{Q_T} (r + β_v v̄)(v - v̄) ≥ 0`
(`ControlProblem.OptimalityVI`).

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 5.9. -/
public theorem_wanted optimal_control_variational_inequality (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hχ : M.χ = 0)
    (C : ControlProblem N) (hC1 : C.C1) (hC2 : C.C2 M) (hC3 : C.C3 M) (hC4 : M.C4)
    {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N} {Hφ₀ Hσ₀ : (ℝ^N) → (ℝ^N) → ℝ^N}
    (hC5 : M.IsCompatibleH2 φ₀ σ₀ Gφ₀ Hφ₀ Gσ₀ Hσ₀) {ub vb : ℝ → (ℝ^N) → ℝ}
    {φb μb σb : SpaceTimeField N} (hopt : C.IsOptimalControl M φ₀ σ₀ ub vb φb μb σb)
    {p r : ℝ → (ℝ^N) → ℝ} {Dp Dr : ℝ → (ℝ^N) → ℝ^N}
    (hadj : C.IsAdjointSolution M ub φb.val μb.val σb.val p r Dp Dr) :
    C.OptimalityVI M ub vb φb.val p r

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted
