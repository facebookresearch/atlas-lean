/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Dynamics.Flow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProductMeasure

/-!
# Piecewise-deterministic waning and boosting

The exposure clock is constructed independently of the initial immune level. Generation
measures restrict this same path law to events with exactly the specified exposure count.
-/

@[expose] public section

namespace WantedExt.Biology.PiecewiseDeterministicWaningBoostingWanted

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-- Positive immune levels, with their inherited Borel measurable space. -/
abbrev ImmuneLevel := {y : ℝ // 0 < y}

/-- Real sequences, read as the interarrival times of the exposure clock; `exposureLaw` makes
them independent exponential waits. -/
abbrev ExposureNoise := ℕ → ℝ

/-- The exogenous exposure law: independent exponential waits of constant rate `Λ > 0`.
The definition is totalized at other rates by Mathlib's exponential measure. -/
noncomputable def exposureLaw (Λ : ℝ≥0) : Measure ExposureNoise :=
  Measure.infinitePi (fun _ : ℕ => expMeasure (Λ : ℝ))

/-- Lift the boost to positive states using its strict increase above the current level. -/
def boost (f : ℝ → ℝ) (hf : ∀ y, 0 < y → y < f y) (y : ImmuneLevel) : ImmuneLevel :=
  ⟨f y, lt_trans y.property (hf y y.property)⟩

/-- The integral time coordinate for waning, based at the threshold `y_c`. -/
noncomputable def timeCoordinate (g : ℝ → ℝ) (y_c y : ImmuneLevel) : ℝ :=
  ∫ η in (y_c : ℝ)..(y : ℝ), (g η)⁻¹

/-- State immediately after the `n`-th exposure; index `0` is the initial state.
The recursion follows the waning flow for each wait and then applies the boost. -/
def postExposure (π : Flow ℝ ImmuneLevel) (F : ImmuneLevel → ImmuneLevel)
    (y : ImmuneLevel) (ω : ExposureNoise) : ℕ → ImmuneLevel
  | 0 => y
  | n + 1 => F (π (ω n) (postExposure π F y ω n))

/-- Immune trajectory driven by the exposure count. Between arrivals it follows the waning
flow from the last post-exposure state. `PoissonProcess.count` (MathlibExt) returns `0` on
infinite arrival sets; this supplies a totalized value on the explosion event. -/
noncomputable def immunePath (π : Flow ℝ ImmuneLevel) (F : ImmuneLevel → ImmuneLevel)
    (t : ℝ≥0) (y : ImmuneLevel) (ω : ExposureNoise) : ImmuneLevel :=
  let n := PoissonProcess.count (fun i ω => ω i) t ω
  π ((t : ℝ) - PoissonProcess.arrivalTime (fun i ω => ω i) n ω)
    (postExposure π F y ω n)

/-- The trajectory law restricted to paths with exactly `k` exposures by time `t`. -/
noncomputable def generation (Λ : ℝ≥0) (π : Flow ℝ ImmuneLevel)
    (F : ImmuneLevel → ImmuneLevel) (k : ℕ) (t : ℝ≥0) (y : ImmuneLevel) :
    Measure ImmuneLevel :=
  Measure.map (immunePath π F t y)
    ((exposureLaw Λ).restrict {ω | PoissonProcess.count (fun i ω => ω i) t ω = k})

/-- No-exposure measure: the surviving exponential clock times the waned point mass. -/
noncomputable def noExposure (Λ : ℝ≥0) (π : Flow ℝ ImmuneLevel)
    (t : ℝ≥0) (y : ImmuneLevel) : Measure ImmuneLevel :=
  ENNReal.ofReal (Real.exp (-(Λ : ℝ) * t)) • Measure.dirac (π (t : ℝ) y)

/-- Joint law of the first exposure time and the immune state immediately after boosting.
Its cumulative state marginal on `[0,t]` is the page's kernel `B¹_t`. -/
noncomputable def firstExposure (Λ : ℝ≥0) (π : Flow ℝ ImmuneLevel)
    (F : ImmuneLevel → ImmuneLevel) (y : ImmuneLevel) : Measure (ℝ × ImmuneLevel) :=
  Measure.map (fun s => (s, F (π s y))) (expMeasure (Λ : ℝ))

/-- Cumulative first-exposure measure, recording the state just after the boost. -/
noncomputable def firstExposureCumulative (Λ : ℝ≥0) (π : Flow ℝ ImmuneLevel)
    (F : ImmuneLevel → ImmuneLevel) (t : ℝ≥0) (y : ImmuneLevel) : Measure ImmuneLevel :=
  Measure.map Prod.snd ((firstExposure Λ π F y).restrict (Icc 0 (t : ℝ) ×ˢ univ))

/-- Renewal convolution `(Φ ⊗ Ψ)_t(y, Γ) = ∫_{[0,t] × (0,∞)} Ψ_{t-s}(z, Γ) Φ_{ds}(y, dz)` of a
time-state measure `Φ y` and a family of state measures `Ψ s z`. On the integration domain,
`toNNReal` represents precisely the remaining time `t-s`. -/
noncomputable def renewalConvolution (Φ : ImmuneLevel → Measure (ℝ × ImmuneLevel))
    (Ψ : ℝ≥0 → ImmuneLevel → Measure ImmuneLevel)
    (t : ℝ≥0) (y : ImmuneLevel) (Γ : Set ImmuneLevel) : ℝ≥0∞ :=
  ∫⁻ sz in Icc 0 (t : ℝ) ×ˢ univ, Ψ ((t : ℝ) - sz.1).toNNReal sz.2 Γ ∂Φ y

/-- The waning-boosting process has an age-independent transition kernel satisfying the
first-exposure renewal equation and its generation expansion. The generation law counts
exactly `k` exposures and has Poisson mass; the full transition law has mass one.

Waning is specified by an all-real-time flow solving `g < 0`, with limits zero forward and
infinity backward. Its integral time coordinate is bijective and translates under the flow.
Boosting is continuously differentiable on positive levels, exceeds the current level,
decreases below the positive threshold and increases above it, diverges at zero, and has
asymptotic increment `δ` and derivative one. Values of `f` and `g` outside positive levels
are immaterial. Borel measurability of the path and kernel is asserted explicitly.

The product of exponential waits is an exogenous Poisson driver shared by every starting
state, rather than an independence assertion about the trajectory that it drives.
The conditional transition claim is stated as the joint-law identity for measurable sets
at ages `a` and `a+t`, avoiding conditioning on a possibly null singleton. Every elapsed
time is nonnegative, including zero. The first-exposure convolution uses its joint time-state
measure, not its cumulative state marginal as an ordinary kernel composition.

Source: O. Diekmann, W. F. de Graaf, M. E. E. Kretzschmar and P. F. M. Teunis,
“Waning and boosting: on the dynamics of immune status”, Journal of Mathematical Biology
(2018), Section 2, hypotheses H_Λ, H_f and H_g, Eqs. (2.1)–(2.7), Definitions 2.1–2.3,
and Eqs. (2.12)–(2.13); Section 4, Lemmas 4.3 and 4.6–4.9.
https://doi.org/10.1007/s00285-018-1239-5 -/
theorem_wanted waning_boosting_renewal
    (Λ : ℝ≥0) (hΛ : 0 < Λ) (g f : ℝ → ℝ) (y_c : ImmuneLevel) (δ : ℝ)
    (π : Flow ℝ ImmuneLevel)
    (hg_neg : ∀ y, 0 < y → g y < 0)
    (hπ_ode : ∀ (t : ℝ) (y : ImmuneLevel),
      HasDerivAt (fun s => (π s y : ℝ)) (g (π t y)) t)
    (hπ_forward : ∀ y, Tendsto (fun t => (π t y : ℝ)) atTop (𝓝 0))
    (hπ_backward : ∀ y, Tendsto (fun t => (π t y : ℝ)) atBot atTop)
    (hf_smooth : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_boost : ∀ y, 0 < y → y < f y)
    (hf_decreasing : StrictAntiOn f (Ioo 0 (y_c : ℝ)))
    (hf_increasing : StrictMonoOn f (Ioi (y_c : ℝ)))
    (hf_zero : Tendsto f (𝓝[>] (0 : ℝ)) atTop)
    (hf_increment : Tendsto (fun y => f y - y) atTop (𝓝 δ))
    (hf_derivative : Tendsto (deriv f) atTop (𝓝 1)) :
    let F := boost f hf_boost
    Function.Bijective (timeCoordinate g y_c) ∧
    (∀ (t : ℝ) (y : ImmuneLevel),
      π t y = Function.invFun (timeCoordinate g y_c) (t + timeCoordinate g y_c y)) ∧
    IsPoissonProcess (PoissonProcess.count (fun (i : ℕ) (ω : ExposureNoise) => ω i)) Λ
      (exposureLaw Λ) ∧
    (∀ᵐ ω ∂exposureLaw Λ, (∀ i, 0 < ω i) ∧
      Tendsto (fun n => PoissonProcess.arrivalTime (fun i ω => ω i) n ω) atTop atTop) ∧
    (∃ Q : ℝ≥0 → Kernel ImmuneLevel ImmuneLevel,
      (∀ t, IsMarkovKernel (Q t)) ∧
      Measurable (fun ty : ℝ≥0 × ImmuneLevel => Q ty.1 ty.2) ∧
      (∀ t, Measurable (fun yω : ImmuneLevel × ExposureNoise =>
        immunePath π F t yω.1 yω.2)) ∧
      (∀ t y, HasLaw (immunePath π F t y) (Q t y) (exposureLaw Λ)) ∧
      (∀ (a t : ℝ≥0) (y : ImmuneLevel) (A Γ : Set ImmuneLevel),
        MeasurableSet A → MeasurableSet Γ →
        exposureLaw Λ {ω | immunePath π F a y ω ∈ A ∧ immunePath π F (a + t) y ω ∈ Γ} =
          ∫⁻ z in A, Q t z Γ ∂Q a y) ∧
      (∀ t y, generation Λ π F 0 t y = noExposure Λ π t y) ∧
      (∀ (t : ℝ≥0) (y : ImmuneLevel) (Γ : Set ImmuneLevel), MeasurableSet Γ →
        firstExposureCumulative Λ π F t y Γ =
          ∫⁻ s in Icc 0 (t : ℝ),
            ENNReal.ofReal ((Λ : ℝ) * Real.exp (-(Λ : ℝ) * s)) *
              Measure.dirac (F (π s y)) Γ) ∧
      (∀ (t : ℝ≥0) (y : ImmuneLevel) (Γ : Set ImmuneLevel), MeasurableSet Γ →
        Q t y Γ = noExposure Λ π t y Γ +
          renewalConvolution (firstExposure Λ π F) (fun s z => Q s z) t y Γ) ∧
      (∀ t y, Q t y = Measure.sum (fun k => generation Λ π F k t y)) ∧
      (∀ (k : ℕ) (t : ℝ≥0) (y : ImmuneLevel) (Γ : Set ImmuneLevel), MeasurableSet Γ →
        generation Λ π F (k + 1) t y Γ =
          renewalConvolution (firstExposure Λ π F) (generation Λ π F k) t y Γ) ∧
      (∀ (k : ℕ) (t : ℝ≥0) (y : ImmuneLevel),
        generation Λ π F k t y univ =
          ENNReal.ofReal (((Λ : ℝ) * t) ^ k / (k.factorial : ℝ) *
            Real.exp (-(Λ : ℝ) * t))) ∧
      (∀ t y, Q t y univ = 1))

end WantedExt.Biology.PiecewiseDeterministicWaningBoostingWanted
