/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Noise near the weak canard of a folded node

This module states covariance growth and early stochastic escape for the explicit weak canard
of the blown-up folded-node normal form. It does not state an exact noisy-SAO overlap threshold:
the cited source derives only an asymptotic scale there, from estimates with unspecified
multiplicative constants.

## References

* [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
  (Theorems 6.1 and 6.4, Appendices B and D)][berglund2010hunting]
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.Neuroscience.NoisyFoldedNodeCanardsWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The two planar coordinates `(x, y)` of the blown-up folded-node normal form. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A two-by-two covariance matrix for deviations in `(x, y)`. -/
abbrev CovarianceMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- The weak primary canard `(x, y) = (-z, z² - μ / 2)`. -/
def weakCanard (μ z : ℝ) : Plane :=
  WithLp.toLp 2 ![-z, z ^ 2 - μ / 2]

/-- The drift matrix `A(x)` of the linearized deviation equation in `z`-time. -/
def driftMatrix (μ x : ℝ) : CovarianceMatrix :=
  !![-4 * x, 2; -2 * (μ + 1), 0]

/-- The source's normalized diffusion matrix `F⁰`, with slow-to-fast noise ratio `ρ`. -/
def diffusionMatrix (ρ : ℝ) : CovarianceMatrix :=
  !![Real.sqrt 2, 0; 0, Real.sqrt 2 * ρ]

/-- The right-hand side of the covariance ODE
`μ V' = A(x) V + V A(x)ᵀ + F⁰(F⁰)ᵀ`. -/
def covarianceRhs (μ ρ x : ℝ) (V : CovarianceMatrix) : CovarianceMatrix :=
  driftMatrix μ x * V + V * (driftMatrix μ x).transpose +
    diffusionMatrix ρ * (diffusionMatrix ρ).transpose

/-- A componentwise solution of the covariance ODE on `[z₀, z₁]`. -/
def IsCovarianceSolution (μ ρ z₀ z₁ : ℝ) (q : ℝ → Plane)
    (V : ℝ → CovarianceMatrix) : Prop :=
  ∀ z ∈ Set.Icc z₀ z₁, ∀ i j,
    HasDerivAt (fun u ↦ V u i j) (covarianceRhs μ ρ (q z 0) (V z) i j / μ) z

/-- A solution of the nonlinear deviation SDE (6.5) from the explicit weak canard, written in
integral form after shifting `z`-time so that `t = 0` corresponds to `z = z₀`. -/
def IsWeakCanardDeviation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (w : Fin 2 → ℝ≥0 → Ω → ℝ) (μ σ ρ z₀ : ℝ)
    (ζ : ℝ≥0 → Ω → Plane) : Prop :=
  Measurable (Function.uncurry ζ) ∧ StronglyAdapted F ζ ∧
  (∀ᵐ ω ∂P, Continuous fun t ↦ ζ t ω) ∧
  ∀ T : ℝ≥0, ∀ᵐ ω ∂P,
    ζ T ω 0 = ζ 0 ω 0 +
      (∫ t in Set.Ioc (0 : ℝ) T,
        2 / μ * (ζ t.toNNReal ω 1 - (ζ t.toNNReal ω 0) ^ 2 -
          2 * weakCanard μ (z₀ + t) 0 * ζ t.toNNReal ω 0)) +
      σ * Real.sqrt (2 / μ) * (w 0 T ω - w 0 0 ω) ∧
    ζ T ω 1 = ζ 0 ω 1 +
      (∫ t in Set.Ioc (0 : ℝ) T,
        -2 / μ * (μ + 1) * ζ t.toNNReal ω 0) +
      ρ * σ * Real.sqrt (2 / μ) * (w 1 T ω - w 1 0 ω)

/-- The event that a deviation stays in the growing tube `D(η)` from `√μ` through `z`. -/
def staysInEarlyEscapeTube {Ω : Type*} (z₀ μ η z : ℝ)
    (ζ : ℝ≥0 → Ω → Plane) : Set Ω :=
  {ω | ∀ t : ℝ≥0, Real.sqrt μ ≤ z₀ + t → z₀ + t ≤ z →
    ‖ζ t ω‖ ^ 2 < η ^ 2 * (z₀ + t)}

/-- **Covariance growth along the weak primary canard.** Uniformly for small positive `μ`, the
diagonal entries of the covariance solution with zero initial covariance grow like `1 / |z|`
before the fold and like `1 / √μ` in its central layer. The off-diagonal entries and the
difference of the diagonal entries remain bounded. The deterministic reference path is the
explicit weak canard, so no generic maximal-canard hypothesis is used.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(Theorem 6.1, (6.8)–(6.11), and Appendix B)][berglund2010hunting]. -/
public theorem_wanted covariance_growth_along_weak_canard
    (z₀ ρ : ℝ) (V : ℝ → ℝ → CovarianceMatrix)
    (hz₀ : -1 < z₀ ∧ z₀ < 0) (hρ : 0 < ρ)
    (hV : ∀ μ, 0 < μ → μ < 1 →
      IsCovarianceSolution μ ρ z₀ (Real.sqrt μ) (weakCanard μ) (V μ))
    (hV₀ : ∀ μ, 0 < μ → μ < 1 → V μ z₀ = 0) :
    ∃ cminus cplus K μ₀ : ℝ,
      0 < cminus ∧ cminus < cplus ∧ 0 < K ∧ 0 < μ₀ ∧ μ₀ < 1 ∧
      ∀ μ, 0 < μ → μ < μ₀ →
        (∀ z ∈ Set.Icc (z₀ + K * μ * |Real.log μ|) (-Real.sqrt μ),
          cminus / |z| ≤ V μ z 0 0 ∧ V μ z 0 0 ≤ cplus / |z| ∧
          cminus / |z| ≤ V μ z 1 1 ∧ V μ z 1 1 ≤ cplus / |z|) ∧
        (∀ z ∈ Set.Icc (-Real.sqrt μ) (Real.sqrt μ),
          cminus / Real.sqrt μ ≤ V μ z 0 0 ∧
            V μ z 0 0 ≤ cplus / Real.sqrt μ ∧
          cminus / Real.sqrt μ ≤ V μ z 1 1 ∧
            V μ z 1 1 ≤ cplus / Real.sqrt μ) ∧
        ∀ z ∈ Set.Icc z₀ (Real.sqrt μ),
          |V μ z 0 1| ≤ cplus ∧ |V μ z 1 0| ≤ cplus ∧
            |V μ z 1 1 - V μ z 0 0| ≤ cplus

/-- **Early escape from the weak primary canard.** For every sufficiently small tube factor
`η > 0`, if the noise satisfies `σ |log σ|^γ₁ ≤ μ^(3/4)`, then the probability of remaining
in the growing tube around the weak canard through `z` is at most
`C₀ |log σ|^γ₂ exp (-κ (z² - μ) / (μ |log σ|))`. The process starts on the weak canard at
the fixed local time `z₀`.

The existential upper bound on `η` records the small-neighbourhood choice in (D.41)–(D.42),
a prerequisite used in the proof before the displayed estimate of Theorem 6.4.

Source: [N. Berglund, B. Gentz and C. Kuehn, *Hunting French ducks in a noisy environment*
(Theorem 6.4, (6.18)–(6.20), and Appendix D)][berglund2010hunting]. -/
public theorem_wanted early_escape_from_weak_canard
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (z₀ ρ : ℝ)
    (w : ℝ → ℝ → Fin 2 → ℝ≥0 → Ω → ℝ)
    (ζ : ℝ → ℝ → ℝ≥0 → Ω → Plane)
    (hz₀ : -1 < z₀ ∧ z₀ < 0) (hρ : 0 < ρ)
    (hw : ∀ μ σ i, 0 < μ → μ < 1 → 0 < σ → IsBrownianReal (w μ σ i) P)
    (hwAdapted : ∀ μ σ i, 0 < μ → μ < 1 → 0 < σ → Adapted F (w μ σ i))
    (hwIndep : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      iIndepFun (fun i ω ↦ fun t ↦ w μ σ i t ω) P)
    (hwIncrements : ∀ μ σ s t, 0 < μ → μ < 1 → 0 < σ → s ≤ t →
      Indep (F s) (MeasurableSpace.comap
        (fun ω ↦ fun i ↦ w μ σ i t ω - w μ σ i s ω) inferInstance) P)
    (hζ : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      IsWeakCanardDeviation P F (w μ σ) μ σ ρ z₀ (ζ μ σ))
    (hζ₀ : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      ∀ᵐ ω ∂P, ζ μ σ 0 ω = 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η, 0 < η → η < η₀ →
        ∃ κ C₀ γ₁ γ₂ μ₀ σ₀ : ℝ,
          0 < κ ∧ 0 < C₀ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ 0 < μ₀ ∧ μ₀ < 1 ∧
          0 < σ₀ ∧ σ₀ < 1 ∧
          ∀ μ σ z, 0 < μ → μ < μ₀ → 0 < σ → σ < σ₀ → Real.sqrt μ < z →
            σ * |Real.log σ| ^ γ₁ ≤ Real.rpow μ (3 / 4 : ℝ) →
            P (staysInEarlyEscapeTube z₀ μ η z (ζ μ σ)) ≤
              ENNReal.ofReal (C₀ * |Real.log σ| ^ γ₂ *
                Real.exp (-κ * (z ^ 2 - μ) / (μ * |Real.log σ|)))

end WantedExt.Biology.Neuroscience.NoisyFoldedNodeCanardsWanted
