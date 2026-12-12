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
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic

/-! # Noise near a folded-node canard

Covariance growth, concentration in covariance tubes, the noise scale at which
secondary canards cease to be distinguishable, and early escape from the weak
canard in the blown-up folded-node normal form.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.NoisyFoldedNodeCanardsWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The two planar coordinates `(x, y)` of the blown-up folded-node normal form. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A two-by-two covariance matrix for deviations in `(x, y)`. -/
abbrev CovarianceMatrix := Matrix (Fin 2) (Fin 2) ℝ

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

/-- A deterministic solution of the blown-up folded-node normal form, with `z` as time. -/
def IsNormalFormSolution (μ z₀ z₁ : ℝ) (q : ℝ → Plane) : Prop :=
  ∀ z ∈ Set.Icc z₀ z₁,
    HasDerivAt (fun u => q u 0) (2 / μ * (q z 1 - (q z 0) ^ 2)) z ∧
    HasDerivAt (fun u => q u 1) (-2 / μ * ((μ + 1) * q z 0 + z)) z

/-- A family of deterministic normal-form solutions with the local scaling of maximal canards:
`x` is comparable to `|z|` before the `√μ` layer and is `O(√μ)` inside it. These are the
concrete local properties of maximal canards used in the covariance estimates. -/
def HasMaximalCanardScaling (z₀ : ℝ) (q : ℝ → ℝ → Plane) : Prop :=
  ∃ amin amax μmax : ℝ,
    0 < amin ∧ amin < amax ∧ 0 < μmax ∧ μmax < 1 ∧
    ∀ μ, 0 < μ → μ < μmax →
      IsNormalFormSolution μ z₀ (Real.sqrt μ) (q μ) ∧
      (∀ z ∈ Set.Icc z₀ (-Real.sqrt μ),
        amin * |z| ≤ q μ z 0 ∧ q μ z 0 ≤ amax * |z|) ∧
      (∀ z ∈ Set.Icc (-Real.sqrt μ) (Real.sqrt μ),
        |q μ z 0| ≤ amax * Real.sqrt μ) ∧
      ∀ z ∈ Set.Icc z₀ (Real.sqrt μ), 0 < 1 - (q μ z 0) ^ 2 + μ

/-- A componentwise solution of the covariance ODE on `[z₀, z₁]`. -/
def IsCovarianceSolution (μ ρ z₀ z₁ : ℝ) (q : ℝ → Plane)
    (V : ℝ → CovarianceMatrix) : Prop :=
  ∀ z ∈ Set.Icc z₀ z₁, ∀ i j,
    HasDerivAt (fun u => V u i j) (covarianceRhs μ ρ (q z 0) (V z) i j / μ) z

/-- The quadratic form `uᵀ V⁻¹ u` defining a covariance tube. -/
def covarianceQuadratic (V : CovarianceMatrix) (u : Plane) : ℝ :=
  ∑ i, ∑ j, u i * V⁻¹ i j * u j

/-- The cross-section of radius `r` of a covariance tube around `center`. -/
def covarianceTubeAt (center : Plane) (V : CovarianceMatrix) (r : ℝ) : Set Plane :=
  {u | covarianceQuadratic V (u - center) < r ^ 2}

/-- A solution of the nonlinear deviation SDE (6.5), written in integral form after shifting
`z`-time so that `t = 0` corresponds to `z = z₀`. The two Brownian coordinates are independent
through hypotheses of the theorems below. -/
def IsDeviationSolution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (w : Fin 2 → ℝ≥0 → Ω → ℝ) (μ σ ρ z₀ : ℝ) (q : ℝ → Plane)
    (ζ : ℝ≥0 → Ω → Plane) : Prop :=
  Measurable (Function.uncurry ζ) ∧ StronglyAdapted F ζ ∧
  (∀ᵐ ω ∂P, Continuous fun t => ζ t ω) ∧
  ∀ T : ℝ≥0, ∀ᵐ ω ∂P,
    ζ T ω 0 = ζ 0 ω 0 +
      (∫ t in Set.Ioc (0 : ℝ) T,
        2 / μ * (ζ t.toNNReal ω 1 - (ζ t.toNNReal ω 0) ^ 2 -
          2 * q (z₀ + t) 0 * ζ t.toNNReal ω 0)) +
      σ * Real.sqrt (2 / μ) * (w 0 T ω - w 0 0 ω) ∧
    ζ T ω 1 = ζ 0 ω 1 +
      (∫ t in Set.Ioc (0 : ℝ) T,
        -2 / μ * (μ + 1) * ζ t.toNNReal ω 0) +
      ρ * σ * Real.sqrt (2 / μ) * (w 1 T ω - w 1 0 ω)

/-- The event that the deviation leaves the covariance tube before `z`. -/
def leavesCovarianceTubeBefore {Ω : Type*} (z₀ z r : ℝ)
    (V : ℝ → CovarianceMatrix) (ζ : ℝ≥0 → Ω → Plane) : Set Ω :=
  {ω | ∃ t : ℝ≥0, z₀ + t < z ∧
    r ^ 2 ≤ covarianceQuadratic (V (z₀ + t)) (ζ t ω)}

/-- The prefactor in the covariance-tube concentration estimate. -/
def concentrationPrefactor (C Δ μ r σ z₀ z : ℝ) (q : ℝ → Plane) : ℝ :=
  1 + C / (Δ * μ) * (r / σ) ^ 2 * ∫ s in z₀..z, q s 0

/-- The weak primary canard `(x, y) = (-z, z² - μ/2)`. -/
def weakCanard (μ z : ℝ) : Plane :=
  WithLp.toLp 2 ![-z, z ^ 2 - μ / 2]

/-- The event that a deviation stays in the growing tube `D(η)` from `√μ` through `z`. -/
def staysInEarlyEscapeTube {Ω : Type*} (z₀ μ η z : ℝ)
    (ζ : ℝ≥0 → Ω → Plane) : Set Ω :=
  {ω | ∀ t : ℝ≥0, Real.sqrt μ ≤ z₀ + t → z₀ + t ≤ z →
    ‖ζ t ω‖ ^ 2 < η ^ 2 * (z₀ + t)}

/-- The critical noise scale for the `k`-th secondary canard. -/
def criticalNoise (μ c₀ : ℝ) (k : ℕ) : ℝ :=
  Real.rpow μ (1 / 4 : ℝ) *
    Real.exp (-c₀ * (((2 * k + 1 : ℕ) : ℝ) ^ 2) * μ)

/-- **Covariance growth near a folded node.** Uniformly for small positive `μ`, the diagonal
entries of the solution with zero initial covariance grow like `1 / |z|` before the fold and
like `1 / √μ` near it. The off-diagonal entry and the difference of the diagonal entries stay
bounded. A positive-definite initial covariance with itself and its inverse uniformly bounded
satisfies the same estimates without the initial boundary layer.

The deterministic paths solve the blown-up normal form and remain in the source's nondegenerate
region `1 - x² + μ > 0`. The constants are uniform in `z` and `μ`.

Source: N. Berglund, B. Gentz and C. Kuehn, "Hunting French ducks in a noisy environment",
Journal of Differential Equations 252 (2012), 4786–4841, Theorem 6.1 and Appendix B,
https://doi.org/10.1016/j.jde.2012.01.015. -/
public theorem_wanted covariance_growth
    (z₀ ρ M : ℝ) (q : ℝ → ℝ → Plane)
    (V Vbar : ℝ → ℝ → CovarianceMatrix)
    (hz₀ : -1 < z₀ ∧ z₀ < 0) (hρ : 0 < ρ) (hM : 0 < M)
    (hcanard : HasMaximalCanardScaling z₀ q)
    (hV : ∀ μ, 0 < μ → μ < 1 →
      IsCovarianceSolution μ ρ z₀ (Real.sqrt μ) (q μ) (V μ))
    (hV₀ : ∀ μ, 0 < μ → μ < 1 → V μ z₀ = 0)
    (hVbar : ∀ μ, 0 < μ → μ < 1 →
      IsCovarianceSolution μ ρ z₀ (Real.sqrt μ) (q μ) (Vbar μ))
    (hVbarPos : ∀ μ, 0 < μ → μ < 1 → (Vbar μ z₀).PosDef)
    (hVbarBound : ∀ μ, 0 < μ → μ < 1 → ∀ i j,
      |Vbar μ z₀ i j| ≤ M ∧ |(Vbar μ z₀)⁻¹ i j| ≤ M) :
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
        (∀ z ∈ Set.Icc z₀ (Real.sqrt μ),
          |V μ z 0 1| ≤ cplus ∧ |V μ z 1 0| ≤ cplus ∧
            |V μ z 1 1 - V μ z 0 0| ≤ cplus) ∧
        (∀ z ∈ Set.Icc z₀ (-Real.sqrt μ),
          cminus / |z| ≤ Vbar μ z 0 0 ∧ Vbar μ z 0 0 ≤ cplus / |z| ∧
          cminus / |z| ≤ Vbar μ z 1 1 ∧ Vbar μ z 1 1 ≤ cplus / |z|) ∧
        (∀ z ∈ Set.Icc (-Real.sqrt μ) (Real.sqrt μ),
          cminus / Real.sqrt μ ≤ Vbar μ z 0 0 ∧
            Vbar μ z 0 0 ≤ cplus / Real.sqrt μ ∧
          cminus / Real.sqrt μ ≤ Vbar μ z 1 1 ∧
            Vbar μ z 1 1 ≤ cplus / Real.sqrt μ) ∧
        ∀ z ∈ Set.Icc z₀ (Real.sqrt μ),
          |Vbar μ z 0 1| ≤ cplus ∧ |Vbar μ z 1 0| ≤ cplus ∧
            |Vbar μ z 1 1 - Vbar μ z 0 0| ≤ cplus

/-- **Concentration in covariance tubes.** For the nonlinear deviation SDE driven by two
independent Brownian motions, the probability of leaving the covariance tube before `z` has
the source's exponentially small bound. The concrete constant `Cκ` spells out the three
uniform big-O terms in `κ₀ = 1 - O(Δ) - O(r μ⁻³ᐟ⁴) - O(σ²/r²)`.

Source: N. Berglund, B. Gentz and C. Kuehn, "Hunting French ducks in a noisy environment",
Journal of Differential Equations 252 (2012), 4786–4841, Theorem 6.2,
https://doi.org/10.1016/j.jde.2012.01.015. -/
public theorem_wanted concentration_in_covariance_tubes
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (z₀ ρ M : ℝ)
    (q : ℝ → ℝ → Plane) (Vbar : ℝ → ℝ → CovarianceMatrix)
    (w : ℝ → ℝ → Fin 2 → ℝ≥0 → Ω → ℝ)
    (ζ : ℝ → ℝ → ℝ≥0 → Ω → Plane)
    (hz₀ : -1 < z₀ ∧ z₀ < 0) (hρ : 0 < ρ) (hM : 0 < M)
    (hcanard : HasMaximalCanardScaling z₀ q)
    (hVbar : ∀ μ, 0 < μ → μ < 1 →
      IsCovarianceSolution μ ρ z₀ (Real.sqrt μ) (q μ) (Vbar μ))
    (hVbarPos : ∀ μ, 0 < μ → μ < 1 → (Vbar μ z₀).PosDef)
    (hVbarBound : ∀ μ, 0 < μ → μ < 1 → ∀ i j,
      |Vbar μ z₀ i j| ≤ M ∧ |(Vbar μ z₀)⁻¹ i j| ≤ M)
    (hw : ∀ μ σ i, 0 < μ → μ < 1 → 0 < σ → IsBrownianReal (w μ σ i) P)
    (hwAdapted : ∀ μ σ i, 0 < μ → μ < 1 → 0 < σ → Adapted F (w μ σ i))
    (hwIndep : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      iIndepFun (fun i ω => fun t => w μ σ i t ω) P)
    (hwIncrements : ∀ μ σ s t, 0 < μ → μ < 1 → 0 < σ → s ≤ t →
      Indep (F s) (MeasurableSpace.comap
        (fun ω => fun i => w μ σ i t ω - w μ σ i s ω) inferInstance) P)
    (hζ : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      IsDeviationSolution P F (w μ σ) μ σ ρ z₀ (q μ) (ζ μ σ))
    (hζ₀ : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      ∀ᵐ ω ∂P, ζ μ σ 0 ω = 0) :
    ∃ Δ₀ r₀ μ₀ C Cκ : ℝ,
      0 < Δ₀ ∧ 0 < r₀ ∧ 0 < μ₀ ∧ μ₀ < 1 ∧ 0 < C ∧ 0 < Cκ ∧
      ∀ μ σ Δ r z, 0 < μ → μ < μ₀ → 0 < σ → 0 < Δ → Δ < Δ₀ →
        σ < r → r < r₀ * Real.rpow μ (3 / 4 : ℝ) → z₀ ≤ z → z ≤ Real.sqrt μ →
        ∃ κ₀ : ℝ,
          |κ₀ - 1| ≤
              Cκ * (Δ + r * Real.rpow μ (-3 / 4 : ℝ) + σ ^ 2 / r ^ 2) ∧
          P (leavesCovarianceTubeBefore z₀ z r (Vbar μ) (ζ μ σ)) ≤
            ENNReal.ofReal (concentrationPrefactor C Δ μ r σ z₀ z (q μ) *
              Real.exp (-κ₀ * r ^ 2 / (2 * σ ^ 2)))

/-- **Noisy small-amplitude oscillations.** If the distance from the `k`-th secondary canard
to the weak canard has the source's exponential bound and the weak covariance tube contains
the Euclidean ball of its typical width `σ μ⁻¹ᐟ⁴`, then noise above `σₖ(μ)` makes the two
tubes overlap on `z = 0`.

Source: N. Berglund, B. Gentz and C. Kuehn, "Hunting French ducks in a noisy environment",
Journal of Differential Equations 252 (2012), Theorem 4.4 and Corollary 6.3,
https://doi.org/10.1016/j.jde.2012.01.015. -/
public theorem_wanted noisy_sao_tubes_overlap
    (μ σ c₀ : ℝ) (k : ℕ) (weak kth : Plane)
    (weakTube kthTube : Set Plane)
    (hμ : 0 < μ) (hc₀ : c₀ ∈ Set.Icc (Real.pi / 4) 1)
    (hspacing : dist kth weak <
      Real.exp (-c₀ * (((2 * k + 1 : ℕ) : ℝ) ^ 2) * μ))
    (hweakWidth : Metric.ball weak (σ * Real.rpow μ (-1 / 4 : ℝ)) ⊆ weakTube)
    (hkthCenter : kth ∈ kthTube) (hσ : criticalNoise μ c₀ k < σ) :
    (weakTube ∩ kthTube).Nonempty

/-- **Early escape from the weak primary canard.** If the noise is at most
`μ³ᐟ⁴ / |log σ|^γ₁`, the probability of remaining in the growing tube around the weak
canard through `z` decays as
`C₀ |log σ|^γ₂ exp (-κ (z² - μ) / (μ |log σ|))`. In particular, the typical escape
scale is `√(μ |log σ|)`.

Source: N. Berglund, B. Gentz and C. Kuehn, "Hunting French ducks in a noisy environment",
Journal of Differential Equations 252 (2012), Theorem 6.4,
https://doi.org/10.1016/j.jde.2012.01.015. -/
public theorem_wanted early_escape_from_weak_canard
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (z₀ ρ : ℝ)
    (w : ℝ → ℝ → Fin 2 → ℝ≥0 → Ω → ℝ)
    (ζ : ℝ → ℝ → ℝ≥0 → Ω → Plane)
    (hz₀ : z₀ < 0) (hρ : 0 < ρ)
    (hw : ∀ μ σ i, 0 < μ → μ < 1 → 0 < σ → IsBrownianReal (w μ σ i) P)
    (hwAdapted : ∀ μ σ i, 0 < μ → μ < 1 → 0 < σ → Adapted F (w μ σ i))
    (hwIndep : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      iIndepFun (fun i ω => fun t => w μ σ i t ω) P)
    (hwIncrements : ∀ μ σ s t, 0 < μ → μ < 1 → 0 < σ → s ≤ t →
      Indep (F s) (MeasurableSpace.comap
        (fun ω => fun i => w μ σ i t ω - w μ σ i s ω) inferInstance) P)
    (hζ : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      IsDeviationSolution P F (w μ σ) μ σ ρ z₀ (weakCanard μ) (ζ μ σ))
    (hζ₀ : ∀ μ σ, 0 < μ → μ < 1 → 0 < σ →
      ∀ᵐ ω ∂P, ζ μ σ 0 ω = 0) :
    ∀ η, 0 < η → ∃ κ C₀ γ₁ γ₂ μ₀ σ₀ : ℝ,
      0 < κ ∧ 0 < C₀ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ 0 < μ₀ ∧ μ₀ < 1 ∧
      0 < σ₀ ∧ σ₀ < 1 ∧
      ∀ μ σ z, 0 < μ → μ < μ₀ → 0 < σ → σ < σ₀ → Real.sqrt μ < z →
        σ * |Real.log σ| ^ γ₁ ≤ Real.rpow μ (3 / 4 : ℝ) →
        P (staysInEarlyEscapeTube z₀ μ η z (ζ μ σ)) ≤
          ENNReal.ofReal (C₀ * |Real.log σ| ^ γ₂ *
            Real.exp (-κ * (z ^ 2 - μ) / (μ * |Real.log σ|)))

end WantedExt.Biology.NoisyFoldedNodeCanardsWanted
