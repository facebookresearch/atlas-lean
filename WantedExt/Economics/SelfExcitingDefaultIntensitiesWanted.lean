/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Order.Cadlag

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace WantedExt.Economics.SelfExcitingDefaultIntensitiesWanted

abbrev FirmType := (Fin 4 → ℝ≥0) × ℝ

abbrev IntensityFamily (Ω : Type*) := ∀ N : ℕ+, Fin N.val → ℝ≥0 → Ω → ℝ

noncomputable def intensityLeft {Ω : Type*} (lam : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Function.leftLim (fun s ↦ lam s ω) t

def IsLocalItoIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B H J : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable F H ∧
    (∀ (t : ℝ≥0) (k : ℕ), IsItoApproximable P F
      (fun s ω ↦ max (-(k : ℝ)) (min (k : ℝ) (H s ω))) t) ∧
    (∀ t, TendstoInMeasure P
      (fun k : ℕ ↦ itoIntegral P F B
        (fun s ω ↦ max (-(k : ℝ)) (min (k : ℝ) (H s ω))) t) atTop (J t)) ∧
    ∀ᵐ ω ∂P, Continuous (fun t ↦ J t ω) ∧ J 0 ω = 0 ∧
      ∀ t : ℝ≥0, IntervalIntegrable (fun s ↦ (H s.toNNReal ω) ^ 2) volume 0 t

noncomputable def defaultTime {Ω : Type*} (lam : ℝ≥0 → Ω → ℝ) (e : Ω → ℝ)
    (ω : Ω) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
    {t | e ω ≤ ∫ s in (0 : ℝ)..(t : ℝ), lam s.toNNReal ω})

noncomputable def poolDefaultRate {Ω : Type*} (N : ℕ+) (lam : IntensityFamily Ω)
    (e : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ n : Fin N.val, if defaultTime (lam N n) (e n.val) ω ≤ (t : ℝ≥0∞)
    then (1 : ℝ) else 0) / (N.val : ℝ)

def IsSelfExcitingDefaultIntensitySystem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (W : Option ℕ → ℝ≥0 → Ω → ℝ) (e : ℕ → Ω → ℝ)
    (γ : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (p : ∀ N : ℕ+, Fin N.val → FirmType)
    (lam0 : ∀ N : ℕ+, Fin N.val → ℝ≥0) (ε : ℕ+ → ℝ)
    (lam : IntensityFamily Ω) : Prop :=
  ∀ N n,
    StronglyAdapted F (lam N n) ∧
    (∀ᵐ ω ∂P, IsCadlag (fun t ↦ lam N n t ω) ∧
      (∀ t, 0 ≤ lam N n t ω) ∧ lam N n 0 ω = lam0 N n) ∧
    ∃ Jw Jv : ℝ≥0 → Ω → ℝ,
      IsLocalItoIntegral P F (W (some n.val))
        (fun t ω ↦ Real.sqrt (intensityLeft (lam N n) t ω)) Jw ∧
      IsLocalItoIntegral P F (W none) (intensityLeft (lam N n)) Jv ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        lam N n t ω = (lam0 N n : ℝ) -
          ((p N n).1 0 : ℝ) *
            (∫ s in (0 : ℝ)..(t : ℝ), lam N n s.toNNReal ω - ((p N n).1 1 : ℝ)) +
          ((p N n).1 2 : ℝ) * Jw t ω +
          ((p N n).1 3 : ℝ) * poolDefaultRate N lam e t ω +
          ε N * (p N n).2 *
            (Jv t ω - γ * ∫ s in (0 : ℝ)..(t : ℝ),
              lam N n s.toNNReal ω * X s.toNNReal ω)

/-- **Self-exciting default intensities in a large portfolio.** This defines the set of
solutions through the predicate `IsSelfExcitingDefaultIntensitySystem`: membership of a family
`λ` is equivalent to being adapted, having almost surely nonnegative càdlàg paths with the
prescribed initial values, and satisfying, almost surely at all times,
`λ(t) = λ₀ - α ∫₀ᵗ (λ(s) - λ̄) ds + σ ∫₀ᵗ √λ(s-) dW(s)
  + βᶜ Lᴺ(t) + εᴺ βˢ (∫₀ᵗ λ(s-) dV(s) - γ ∫₀ᵗ λ(s) X(s) ds)`.
Here `X(0) = 0` and `X(t) = V(t) - V(0) - γ ∫₀ᵗ X(s) ds`, with `γ > 0`;
`τ = inf {t ≥ 0 | ∫₀ᵗ λ(s) ds ≥ e}`, with the empty infimum equal to `∞`, and
`Lᴺ(t) = N⁻¹ ∑ₙ 1{τᴺⁿ ≤ t}`. Types are ordered as `(α, λ̄, σ, βᶜ, βˢ) ∈ ℝ₊⁴ × ℝ`,
pool sizes are positive, and initial intensities are nonnegative. The Itô integrals use
predictable left limits on `(0,t]`: `IsLocalItoIntegral` requires continuous versions of the
limits in probability of the existing Itô integrals of the truncations
`max (-k) (min k H)`, with locally square-integrable paths. The independent standard Brownian
motions and independent rate-one exponential thresholds are carried by one filtered probability
space; Brownian increments are independent of its past and thresholds are measurable initially.
The systematic factor is continuous and adapted. Firm types and initial intensities are
uniformly bounded, their two separate empirical marginals converge weakly (tested against
bounded continuous functions), and `εᴺ > 0` tends to zero. The recorded object is this set,
which may be empty; it does not select a solution or assert existence, uniqueness, a joint
empirical limit, or convergence of the solutions as the pool size grows.

Source: K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios:
typical events”, The Annals of Applied Probability 23(1) (2013), 348–385,
https://doi.org/10.1214/12-AAP845; https://arxiv.org/abs/1104.1773v3,
Section 2, equations (2.1)–(2.4), Assumptions 2.2–2.3. -/
def_wanted self_exciting_default_intensity_system
    (Ω : Type*) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (W : Option ℕ → ℝ≥0 → Ω → ℝ)
    (e : ℕ → Ω → ℝ)
    (hW : ∀ i, IsBrownianReal (W i) P)
    (hWind : iIndepFun (fun i ω ↦ fun t ↦ W i t ω) P)
    (hWF : ∀ i, StronglyAdapted F (W i))
    (hWpast : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W i t ω - W i s ω) inferInstance) (F s) P)
    (he : ∀ n, HasLaw (e n) (expMeasure 1) P)
    (heind : iIndepFun e P)
    (heW : IndepFun (fun ω ↦ fun n ↦ e n ω)
      (fun ω ↦ fun i t ↦ W i t ω) P)
    (heF : ∀ n, Measurable[F 0] (e n))
    (γ : ℝ) (hγ : 0 < γ) (X : ℝ≥0 → Ω → ℝ)
    (hXF : StronglyAdapted F X)
    (hX : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) ∧ X 0 ω = 0 ∧
      ∀ t : ℝ≥0, X t ω = W none t ω - W none 0 ω -
        γ * ∫ s in (0 : ℝ)..(t : ℝ), X s.toNNReal ω)
    (p : ∀ N : ℕ+, Fin N.val → FirmType)
    (lam0 : ∀ N : ℕ+, Fin N.val → ℝ≥0) (ε : ℕ+ → ℝ)
    (hεpos : ∀ N, 0 < ε N)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ N n,
      (∀ k : Fin 4, ((p N n).1 k : ℝ) ≤ C) ∧
        |(p N n).2| ≤ C ∧ (lam0 N n : ℝ) ≤ C)
    (π : ProbabilityMeasure FirmType) (Λ₀ : ProbabilityMeasure ℝ≥0)
    (hp : ∀ f : FirmType →ᵇ ℝ,
      Tendsto (fun N : ℕ+ ↦ (∑ n : Fin N.val, f (p N n)) / (N.val : ℝ)) atTop
        (𝓝 (∫ q, f q ∂(π : Measure FirmType))))
    (hlam0 : ∀ f : ℝ≥0 →ᵇ ℝ,
      Tendsto (fun N : ℕ+ ↦ (∑ n : Fin N.val, f (lam0 N n)) / (N.val : ℝ)) atTop
        (𝓝 (∫ q, f q ∂(Λ₀ : Measure ℝ≥0))))
    (hε : Tendsto ε atTop (𝓝 0)) :
    {systems : Set (IntensityFamily Ω) // ∀ lam, lam ∈ systems ↔
      IsSelfExcitingDefaultIntensitySystem P F W e γ X p lam0 ε lam}

end WantedExt.Economics.SelfExcitingDefaultIntensitiesWanted
