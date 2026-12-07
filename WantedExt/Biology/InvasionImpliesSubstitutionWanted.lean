/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Invasion implies substitution in fluctuating environments

The Cai–Geritz substitution statement for similar strategies in a finite-dimensional real
strategy space, using the resident invariant law to define invasion fitness.
-/

@[expose] public section

namespace WantedExt.Biology.InvasionImpliesSubstitutionWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
open scoped NNReal

/-- Differential and algebraic feedback coordinates. -/
abbrev Environment (a b : ℕ) := (Fin a → ℝ) × (Fin b → ℝ)

/-- Densities, differential feedback coordinates, and external state.
The algebraic feedback coordinates are recovered by the model's `environment`. -/
abbrev PopulationState (k a d : ℕ) := (Fin k → ℝ) × ((Fin a → ℝ) × (Fin d → ℝ))

/-- Uniform left-endpoint sums for the Itô integral on `[0,t]`. -/
noncomputable def itoSums {Ω : Type*} {d m : ℕ}
    (C : ℝ≥0 → Ω → Fin d → Fin m → ℝ) (W : ℝ≥0 → Ω → Fin m → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : Fin d → ℝ :=
  fun i => ∑ j ∈ Finset.range (n + 1), ∑ h : Fin m,
    C (t * j / (n + 1)) ω i h *
      (W (t * (j + 1) / (n + 1)) ω h - W (t * j / (n + 1)) ω h)

/-- Stationarity and ergodicity of a continuous-time process started with law `μ`.
Ergodicity concerns events invariant under every nonnegative time shift. -/
def IsStationaryErgodic {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (μ : Measure E) (F : E → ℝ≥0 → Ω → E) : Prop :=
  Measurable (fun v : E × Ω => fun t : ℝ≥0 => F v.1 t v.2) ∧
  (∀ t, Measure.map (fun v : E × Ω => F v.1 t v.2) (μ.prod P) = μ) ∧
  let ρ := Measure.map (fun v : E × Ω => fun t : ℝ≥0 => F v.1 t v.2) (μ.prod P)
  (∀ t : ℝ≥0, Measure.map (fun z : ℝ≥0 → E => fun u => z (u + t)) ρ = ρ) ∧
  ∀ s : Set (ℝ≥0 → E), MeasurableSet s →
    (∀ t : ℝ≥0, (fun z : ℝ≥0 → E => fun u => z (u + t)) ⁻¹' s =ᵐ[ρ] s) →
    ρ s = 0 ∨ ρ s = 1

/-- The population and feedback equations driven by an autonomous external Itô diffusion.
`flow` uses physical time. The algebraic equation is solved by `environment`, so initial
states specify only the differential coordinates. The diffusion equation is expressed by
convergence in probability of left-endpoint Itô sums; the Brownian increments are independent
of the past of both the noise and the population. Smooth coefficients and global continuous
solutions make the usual regularity and nonexplosion requirements explicit. -/
structure FluctuatingModel {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Measure Ω)
    (a b d m : ℕ) where
  f : E → Environment a b → (Fin d → ℝ) → ℝ
  G₁ : Environment a b → (Fin d → ℝ) → (Fin a → ℝ)
  G₂ : Environment a b → (Fin d → ℝ) → (Fin b → ℝ)
  H₁ : E → Environment a b → (Fin d → ℝ) → (Fin a → ℝ)
  H₂ : E → Environment a b → (Fin d → ℝ) → (Fin b → ℝ)
  A : (Fin d → ℝ) → (Fin d → ℝ)
  B : (Fin d → ℝ) → Fin d → Fin m → ℝ
  W : ℝ≥0 → Ω → Fin m → ℝ
  external : (Fin d → ℝ) → ℝ≥0 → Ω → (Fin d → ℝ)
  environment : (k : ℕ) → (Fin k → E) → PopulationState k a d → Environment a b
  flow : (k : ℕ) → (Fin k → E) → PopulationState k a d → ℝ≥0 → Ω →
    PopulationState k a d
  smooth_f : ContDiff ℝ 2 (fun z : (E × Environment a b) × (Fin d → ℝ) =>
    f z.1.1 z.1.2 z.2)
  smooth_G₁ : ContDiff ℝ 2 (fun z : Environment a b × (Fin d → ℝ) => G₁ z.1 z.2)
  smooth_G₂ : ContDiff ℝ 2 (fun z : Environment a b × (Fin d → ℝ) => G₂ z.1 z.2)
  smooth_H₁ : ContDiff ℝ 2 (fun z : (E × Environment a b) × (Fin d → ℝ) =>
    H₁ z.1.1 z.1.2 z.2)
  smooth_H₂ : ContDiff ℝ 2 (fun z : (E × Environment a b) × (Fin d → ℝ) =>
    H₂ z.1.1 z.1.2 z.2)
  smooth_A : ContDiff ℝ 2 A
  smooth_B : ContDiff ℝ 2 B
  smooth_environment : ∀ k,
    ContDiff ℝ 2 (fun v : (Fin k → E) × PopulationState k a d => environment k v.1 v.2)
  differential_coordinates : ∀ k q z, (environment k q z).1 = z.2.1
  identical_strategies : ∀ k x z,
    environment k (fun _ => x) z = environment 1 (fun _ => x) (fun _ => ∑ i, z.1 i, z.2)
  algebraic_equation : ∀ k q z, (∀ i, 0 ≤ z.1 i) →
    (environment k q z).2 = G₂ (environment k q z) z.2.2 +
      ∑ i, z.1 i • H₂ (q i) (environment k q z) z.2.2
  brownian : ∀ h : Fin m, IsBrownianReal (fun t ω => W t ω h) P
  independent_coordinates : iIndepFun (fun h : Fin m => fun ω => fun t => W t ω h) P
  measurable_flow : ∀ k q t,
    Measurable (fun v : PopulationState k a d × Ω => flow k q v.1 t v.2)
  continuous_flow : ∀ᵐ ω ∂P, ∀ k,
    Continuous (fun v : (Fin k → E) × PopulationState k a d × ℝ≥0 =>
      flow k v.1 v.2.1 v.2.2 ω)
  initial : ∀ k q z ω, flow k q z 0 ω = z
  autonomous : ∀ k q z t ω, (flow k q z t ω).2.2 = external z.2.2 t ω
  independent_future : ∀ k q z s t, s ≤ t →
    IndepFun (fun ω => W t ω - W s ω)
      (fun ω => fun u : {u : ℝ≥0 // u ≤ s} => (W u ω, flow k q z u ω)) P
  diffusion_equation : ∀ θ t,
    TendstoInMeasure P (fun n =>
      itoSums (fun s ω => B (external θ s ω)) W t n) atTop
      (fun ω => external θ t ω - θ -
        ∫ s in (0 : ℝ)..(t : ℝ), A (external θ (Real.toNNReal s) ω))
  population_equation : ∀ᵐ ω ∂P, ∀ k q z, (∀ i, 0 ≤ z.1 i) →
    ∀ t : ℝ, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s : ℝ => (flow k q z (Real.toNNReal s) ω).1 i)
        (f (q i) (environment k q (flow k q z (Real.toNNReal t) ω))
          (flow k q z (Real.toNNReal t) ω).2.2 *
          (flow k q z (Real.toNNReal t) ω).1 i) (Set.Ici 0) t
  feedback_equation : ∀ᵐ ω ∂P, ∀ k q z, (∀ i, 0 ≤ z.1 i) →
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s : ℝ => (flow k q z (Real.toNNReal s) ω).2.1)
        (G₁ (environment k q (flow k q z (Real.toNNReal t) ω))
          (flow k q z (Real.toNNReal t) ω).2.2 +
          ∑ i, (flow k q z (Real.toNNReal t) ω).1 i •
            H₁ (q i) (environment k q (flow k q z (Real.toNNReal t) ω))
              (flow k q z (Real.toNNReal t) ω).2.2) (Set.Ici 0) t
  positive : ∀ᵐ ω ∂P, ∀ k q z, (∀ i, 0 ≤ z.1 i) →
    ∀ t i, 0 < z.1 i → 0 < (flow k q z t ω).1 i

/-- Invasion fitness evaluated under the resident's invariant law. -/
noncomputable def invasionFitness {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {a b d m : ℕ} (M : FluctuatingModel (E := E) P a b d m)
    (μ : E → Measure (PopulationState 1 a d)) (r y : E) : ℝ :=
  ∫ z, M.f y (M.environment 1 (fun _ => r) z) z.2.2 ∂μ r

/-- A resident invariant probability law off extinction, with zero growth and invasion fitness
identified with almost-sure time averages. Persistence is the invariant-law small-density
condition of Cai–Geritz, Definition 1. -/
def IsResident {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {a b d m : ℕ}
    (M : FluctuatingModel (E := E) P a b d m) (μ : E → Measure (PopulationState 1 a d))
    (U : Set E) (r : E) : Prop :=
  IsProbabilityMeasure (μ r) ∧
  (∀ᵐ z ∂μ r, 0 < z.1 0) ∧
  IsStationaryErgodic P (μ r) (M.flow 1 (fun _ => r)) ∧
  invasionFitness M μ r r = 0 ∧
  (∀ ε : ℝ, 0 < ε → ∃ η > 0,
    (μ r) {z | z.1 0 ≤ η} ≤ ENNReal.ofReal ε) ∧
  ∀ y ∈ U, ∀ᵐ z ∂μ r, ∀ᵐ ω ∂P,
    Tendsto (fun t : ℝ => t⁻¹ *
      ∫ s in (0 : ℝ)..t,
        M.f y (M.environment 1 (fun _ => r)
          (M.flow 1 (fun _ => r) z (Real.toNNReal s) ω))
          (M.flow 1 (fun _ => r) z (Real.toNNReal s) ω).2.2)
      atTop (𝓝 (invasionFitness M μ r y))

/-- The two similar strategies `x + ε ξ₁` and `x + ε ξ₂`. -/
def similarStrategies {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x ξ₁ ξ₂ : E) (ε : ℝ) : Fin 2 → E :=
  fun i => x + ε • (if i = 0 then ξ₁ else ξ₂)

/-- Split the resident density into frequencies `1-p` and `p`, preserving the differential
environment and external state; algebraic feedback is recovered for the new strategies. -/
def splitResident {a d : ℕ} (p : ℝ) (z : PopulationState 1 a d) :
    PopulationState 2 a d :=
  (fun i => (if i = 0 then 1 - p else p) * z.1 0, z.2)

/-- Frequency of the second population at slow time `t₁`, hence physical time `t₁/ε`.
Only positive `ε` is used in the statement. -/
noncomputable def slowFrequency {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {a b d m : ℕ} (M : FluctuatingModel (E := E) P a b d m)
    (x ξ₁ ξ₂ : E) (p : ℝ) (z : PopulationState 1 a d) (ε : ℝ) (t₁ : ℝ≥0) (ω : Ω) : ℝ :=
  let v := M.flow 2 (similarStrategies x ξ₁ ξ₂ ε) (splitResident p z)
    (Real.toNNReal ((t₁ : ℝ) / ε)) ω
  v.1 1 / (v.1 0 + v.1 1)

/-- Supremum of the frequency error over the entire slow-time tail.
For interior `p` and positive resident density the frequency lies in `[0,1]` almost surely,
so for `q ∈ {0,1}` this is a bounded, nonempty real supremum. -/
noncomputable def tailDeviation {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {a b d m : ℕ} (M : FluctuatingModel (E := E) P a b d m)
    (x ξ₁ ξ₂ : E) (p q : ℝ) (z : PopulationState 1 a d) (T : ℝ≥0) (ε : ℝ) (ω : Ω) : ℝ :=
  sSup {v : ℝ | ∃ t₁ : ℝ≥0, T ≤ t₁ ∧
    v = |slowFrequency M x ξ₁ ξ₂ p z ε t₁ ω - q|}

/-- Directional selection for the difference between the two strategy deviations. -/
noncomputable def directionalSelection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : E → E → ℝ) (x ξ₁ ξ₂ : E) : ℝ :=
  fderiv ℝ (S x) x (ξ₂ - ξ₁)

/-- The scalar specialization uses the existing fitness-gradient prerequisite exactly. -/
public theorem directionalSelection_real (S : ℝ → ℝ → ℝ) (x ξ₁ ξ₂ : ℝ) :
    directionalSelection S x ξ₁ ξ₂ = fitnessGradient S x * (ξ₂ - ξ₁) := by
  simp [directionalSelection, fderiv_eq_smul_deriv, fitnessGradient, mul_comm]

/-- **Invasion implies substitution for similar strategies in a fluctuating environment.**
In the smooth population–feedback model with an autonomous ergodic external diffusion,
let nearby residents be stochastically persistent with invariant laws off extinction.
Assume locally square-integrable per-capita growth, smooth invasion fitness, and nonzero
directional selection `c = fderiv ℝ (S x) x (ξ₂ - ξ₁)`.
For each fixed `p ∈ (0,1)` and `δ ∈ (0,1)`, there is a deterministic slow time `T` such that,
for almost every resident initial state and almost every noise realization, the actual
right-hand limit as `ε ↓ 0` of the supremum over all `t₁ ≥ T` exists and is at most `δ`.
The winner is population two for positive invasion fitness against population one and
negative reverse fitness; the opposite signs
give population one. The displayed sign alternatives hold for all sufficiently small
positive `ε`; no exact finite-`ε` antisymmetry is asserted.

The time is chosen after `p`, as in Appendix C; absorbing endpoints are excluded.
In several dimensions, nonzero directional selection excludes deviations orthogonal to the
selection gradient; `directionalSelection_real` gives the exact one-dimensional specialization.
The continuous global solution, smoothness, and nearby resident-family conditions spell out
the regularity of the model and fitness used in Section 2.

Source: Y. Cai and S. A. H. Geritz, "Resident-invader dynamics of similar strategies in
fluctuating environments", Journal of Mathematical Biology 81 (2020), 907–959, Section 2,
equations (2.1)–(2.11), Definition 1, Lemma 1, Theorem 1 and Appendix C,
https://doi.org/10.1007/s00285-020-01532-8. -/
public theorem_wanted invasion_implies_substitution {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Measure Ω) [IsProbabilityMeasure P] (a b d m : ℕ)
    (M : FluctuatingModel (E := E) P a b d m) (ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure ν] (μ : E → Measure (PopulationState 1 a d))
    (U : Set E) (x ξ₁ ξ₂ : E) (hU : U ∈ 𝓝 x)
    (hexternal : IsStationaryErgodic P ν M.external)
    (hresident : ∀ r ∈ U, IsResident M μ U r)
    (hmarginal : ∀ r ∈ U, Measure.map (fun z : PopulationState 1 a d => z.2.2) (μ r) = ν)
    (hfitness : ContDiffOn ℝ 2 (fun z : E × E => invasionFitness M μ z.1 z.2) (U ×ˢ U))
    (hL₂ : ∀ᶠ y in 𝓝 x, MemLp (fun z => M.f y (M.environment 1 (fun _ => x) z) z.2.2)
      2 (μ x)) (hdistinct : ξ₁ ≠ ξ₂)
    (hselection : directionalSelection (invasionFitness M μ) x ξ₁ ξ₂ ≠ 0) :
    let c := directionalSelection (invasionFitness M μ) x ξ₁ ξ₂
    let pstar : ℝ := if 0 < c then 1 else 0
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (0 < c → 0 < invasionFitness M μ (x + ε • ξ₁) (x + ε • ξ₂) ∧
        invasionFitness M μ (x + ε • ξ₂) (x + ε • ξ₁) < 0 ∧ pstar = 1) ∧
      (c < 0 → invasionFitness M μ (x + ε • ξ₁) (x + ε • ξ₂) < 0 ∧
        0 < invasionFitness M μ (x + ε • ξ₂) (x + ε • ξ₁) ∧ pstar = 0)) ∧
    ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ T : ℝ≥0, ∀ᵐ z ∂μ x, ∀ᵐ ω ∂P,
        ∃ l : ℝ, Tendsto (fun ε : ℝ => tailDeviation M x ξ₁ ξ₂ p pstar z T ε ω)
          (𝓝[>] (0 : ℝ)) (𝓝 l) ∧ l ≤ δ

end WantedExt.Biology.InvasionImpliesSubstitutionWanted
