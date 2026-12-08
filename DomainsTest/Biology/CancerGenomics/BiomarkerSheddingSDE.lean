/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for the biomarker-shedding SDE model: the tumour–immune system, the shedding rate, the
mean and variance curves, the explicit multiplicative-noise path, the backward equation, the
detection delay and the SDE solution notion. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.BiomarkerSheddingSDE

/-- Unit parameters with carrying capacity `2`. -/
def unitParams : TumourImmuneParams :=
  ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 2⟩

/-- Unit shedding weights. -/
def unitWeights : SheddingWeights :=
  ⟨1, 1, 1, 1⟩

/-! ### The tumour–immune system and the shedding rate -/

example : IsTumourImmuneSolution unitParams (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro t _
  refine ⟨?_, ?_, ?_⟩ <;> simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)

/-- A positive constant evasive population without T cells is not a solution: it grows. -/
example : ¬ IsTumourImmuneSolution unitParams (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro h
  have h1 := (h 0 le_rfl).1
  have h2 := hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (1 : ℝ)
  have := (uniqueDiffOn_Ici (0 : ℝ) 0 (mem_Ici.2 le_rfl)).eq_deriv _ h1 h2
  norm_num [unitParams] at this

example : sheddingRate unitParams unitWeights (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 = 4 := by
  norm_num [sheddingRate, unitParams, unitWeights]

example : sheddingRate unitParams ⟨1, 0, 0, 0⟩ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 = 1 := by
  norm_num [sheddingRate, unitParams]

example : sheddingRate unitParams ⟨0, 0, 1, 0⟩ (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 1) 0 ≠ 0 := by
  norm_num [sheddingRate, unitParams]

/-- Parameters with the coexistence equilibrium `E = B = I = 1`. -/
def coexistParams : TumourImmuneParams :=
  ⟨2, 8, 1, 2, 1, 2, 3, 1, 2, 4⟩

/-- The coexistence equilibrium `E = B = I = 1` is a constant solution. -/
example : IsTumourImmuneSolution coexistParams (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro t _
  refine ⟨?_, ?_, ?_⟩ <;>
    convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ) using 1 <;>
    norm_num [coexistParams]

/-- At the coexistence equilibrium: apoptotic release `α E I = 1` and `β B I = 2` from the two
subpopulations, and necrotic release `r E (E + p B) / K = 1` from the evasive one. -/
example :
    sheddingRate coexistParams ⟨1, 0, 0, 0⟩ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 = 1 ∧
      sheddingRate coexistParams ⟨0, 1, 0, 0⟩ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 = 2 ∧
      sheddingRate coexistParams ⟨0, 0, 1, 0⟩ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 = 1 := by
  norm_num [sheddingRate, coexistParams]

/-! ### Mean and variance curves -/

example (η c₀ t : ℝ) : meanCurve η c₀ (fun _ ↦ 0) t = c₀ * exp (-η * t) := by
  simp [meanCurve]

private theorem meanCurve_zero_one (t : ℝ) : meanCurve 0 0 (fun _ ↦ 1) t = t := by
  simp [meanCurve]

example : meanCurve 0 0 (fun _ ↦ 1) 1 ≠ 0 := by
  rw [meanCurve_zero_one]
  norm_num

private theorem multVariance_one (t : ℝ) : multVariance 1 0 1 (fun _ ↦ 0) t = exp t - 1 := by
  simp [multVariance, meanCurve]

example : multVariance 1 0 1 (fun _ ↦ 0) 1 ≠ 0 := by
  rw [multVariance_one]
  have := add_one_lt_exp (x := 1) one_ne_zero
  linarith

example (t : ℝ) : multVariance 0 0 0 (fun _ ↦ 1) t = 0 := by
  have h : (fun s ↦ 2 * exp ((0 ^ 2 - 2 * 0) * (t - s)) * meanCurve 0 0 (fun _ ↦ 1) s * 1) =
      fun s : ℝ ↦ 2 * s := by
    funext s
    rw [meanCurve_zero_one]
    simp
  simp only [multVariance]
  rw [h, intervalIntegral.integral_const_mul, integral_id, meanCurve_zero_one]
  ring

example (t : ℝ) : sqrtVariance 1 0 1 (fun _ ↦ 0) t = t := by
  simp [sqrtVariance, meanCurve]

example (t : ℝ) : sqrtVariance 0 0 0 (fun _ ↦ 1) t = 0 := by
  have h : (fun s ↦ (2 * 1 + 0 ^ 2) * exp (-2 * 0 * (t - s)) * meanCurve 0 0 (fun _ ↦ 1) s) =
      fun s : ℝ ↦ 2 * s := by
    funext s
    rw [meanCurve_zero_one]
    simp
  simp only [sqrtVariance]
  rw [h, intervalIntegral.integral_const_mul, integral_id, meanCurve_zero_one]
  ring

example : sqrtVariance 1 0 1 (fun _ ↦ 0) 1 ≠ 0 := by
  simp [sqrtVariance, meanCurve]

/-- The mean ODE has `meanCurve` as its only solution: here `m t = 1 + t` for `f ≡ 1`, `η = 0`. -/
example (t : ℝ) : meanCurve 0 1 (fun _ ↦ 1) t = 1 + t := by
  have h := (meanCurve_ode (f := fun _ ↦ 1) continuous_const 0 1).2.2 (fun t ↦ 1 + t)
    (by norm_num) (fun t ↦ by simpa using (hasDerivAt_id t).const_add 1)
  exact (h t).symm

/-! ### The backward equation -/

example : detectionDriftP 2 0 1 1 = 4 ∧ detectionSourceQ 1 1 = -2 := by
  norm_num [detectionDriftP, detectionSourceQ]

example : detectionDriftP 2 1 1 1 ≠ 4 ∧ detectionSourceQ 1 0 = 0 := by
  norm_num [detectionDriftP, detectionSourceQ]

example : detectionDriftP 2 1 1 1 = 2 := by
  norm_num [detectionDriftP]

/-- `u (t, x) = (1 - x) / 2` solves the backward equation for `f ≡ 2`, `η = 0`, `σ = 1`. -/
example : IsBackwardSolution (fun _ ↦ 2) 0 1 (fun _ x ↦ (1 - x) / 2) := by
  have hc : Continuous fun p : ℝ × ℝ ↦ (1 - p.2) / 2 := by fun_prop
  refine ⟨hc.continuousOn, fun _ _ ↦ by norm_num, fun _ _ ↦ 0, fun _ _ ↦ -1 / 2,
    fun _ _ ↦ 0, continuousOn_const, continuousOn_const, continuousOn_const,
    fun t _ x _ ↦ ⟨hasDerivWithinAt_const _ _ _, ?_, hasDerivAt_const _ _, by ring⟩⟩
  simpa using ((hasDerivAt_id x).const_sub 1).div_const 2

/-- The zero function is not a solution of the backward equation. -/
example : ¬ IsBackwardSolution (fun _ ↦ 2) 0 1 (fun _ _ ↦ 0) := by
  intro h
  have := (isBackwardSolution_const_iff (fstar := 2) (η := 0) (σ := 1) one_ne_zero
    (k := fun _ ↦ 0) (k₁ := fun _ ↦ 0) (k₂ := fun _ ↦ 0) continuousOn_const rfl
    continuousOn_const continuousOn_const (fun x _ ↦ hasDerivAt_const x 0)
    (fun x _ ↦ hasDerivAt_const x 0)).1 h (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num [detectionDriftP, detectionSourceQ] at this

/-! ### The detection delay -/

example : detectionDelay (fun s (_ : Unit) ↦ (s : ℝ)) 0 () = 1 := by
  apply le_antisymm
  · refine (iInf₂_le (1 : ℝ≥0) ⟨zero_lt_one, by norm_num⟩).trans ?_
    simp
  · refine le_iInf₂ fun s hs ↦ ?_
    have : (1 : ℝ≥0) ≤ s := by exact_mod_cast hs.2
    simpa using this

example : detectionDelay (fun _ (_ : Unit) ↦ (0 : ℝ)) 0 () = ⊤ := by
  simp [detectionDelay]

/-- Started at `t₀ = 1`, the path `s - 1` first reaches `1` at `s = 2`, a delay of `1`. -/
example : detectionDelay (fun s (_ : Unit) ↦ (s : ℝ) - 1) 1 () = 1 := by
  apply le_antisymm
  · refine (iInf₂_le (2 : ℝ≥0) ⟨by norm_num, by norm_num⟩).trans ?_
    have : (2 : ℝ≥0) - 1 = 1 := tsub_eq_of_eq_add (by norm_num)
    rw [this]
    simp
  · refine le_iInf₂ fun s hs ↦ ?_
    have h : (1 : ℝ) ≤ (s : ℝ) - 1 := hs.2
    have h2 : (1 : ℝ≥0) + 1 ≤ s := by
      have : (2 : ℝ) ≤ s := by linarith
      rw [one_add_one_eq_two]
      exact_mod_cast this
    have : (1 : ℝ≥0) ≤ s - 1 := le_tsub_of_add_le_left h2
    exact_mod_cast this

/-! ### The explicit multiplicative-noise path -/

example (σ η : ℝ) (W : ℝ≥0 → Unit → ℝ) (t : ℝ≥0) : propagator σ η W t t () = 1 := by
  simp [propagator]

example (η : ℝ) (s t : ℝ≥0) :
    propagator 0 η (fun _ (_ : Unit) ↦ 0) s t () = exp (-η * ((t : ℝ) - s)) := by
  simp [propagator]

example : propagator 1 0 (fun s (_ : Unit) ↦ (s : ℝ)) 0 1 () ≠ 1 := by
  simp only [propagator, NNReal.coe_one, NNReal.coe_zero]
  norm_num

example (η c₀ : ℝ) (t : ℝ≥0) :
    multPath 0 η c₀ (fun _ ↦ 0) (fun _ (_ : Unit) ↦ 0) t () = c₀ * exp (-η * t) := by
  simp [multPath, propagator]

example (t : ℝ≥0) : multPath 0 0 0 (fun _ ↦ 1) (fun _ (_ : Unit) ↦ 0) t () = t := by
  simp [multPath, propagator]

example : multPath 0 0 0 (fun _ ↦ 1) (fun _ (_ : Unit) ↦ 0) 1 () ≠ 0 := by
  simp [multPath, propagator]

/-- With no noise, the explicit path has mean `meanCurve`; the theorem applies to any
pre-Brownian `W` with measurable coordinates and continuous paths. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (t : ℝ≥0) :
    ∫ ω, multPath 1 0 1 (fun _ ↦ 0) W t ω ∂P = 1 ∧
      variance (multPath 1 0 1 (fun _ ↦ 0) W t) P = exp t - 1 := by
  have h1 := integral_multPath (σ := 1) (η := 0) (c₀ := 1) hW hWm hWc continuous_const
    (fun _ _ ↦ le_rfl) zero_le_one t
  have h2 := (variance_multPath (σ := 1) (η := 0) (c₀ := 1) hW hWm hWc continuous_const
    (fun _ _ ↦ le_rfl) zero_le_one t).2
  refine ⟨by simpa [meanCurve] using h1, by simpa [multVariance, meanCurve] using h2⟩

/-! ### Solutions of the SDE -/

/-- The zero elementary integrand. -/
def zeroIntegrand {Ω : Type*} {mΩ : MeasurableSpace Ω} (F : Filtration ℝ≥0 mΩ) :
    ElementaryIntegrand F where
  n := 0
  time := fun _ ↦ 0
  monotone_time := fun _ _ _ ↦ le_rfl
  coeff := fun i ↦ i.elim0
  measurable_coeff := fun i ↦ i.elim0
  bound := 0
  abs_coeff_le := fun i ↦ i.elim0

theorem toProcess_zeroIntegrand {Ω : Type*} {mΩ : MeasurableSpace Ω} (F : Filtration ℝ≥0 mΩ) :
    (zeroIntegrand F).toProcess = fun _ _ ↦ 0 := by
  funext s ω
  simp [ElementaryIntegrand.toProcess, zeroIntegrand]

theorem itoIntegral_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    (t : ℝ≥0) : itoIntegral P F W (fun _ _ ↦ 0) t =ᵐ[P] 0 := by
  have h := itoIntegral_toProcess_ae_eq hW.toIsPreBrownianReal hWF hInd (zeroIntegrand F) t
  rw [toProcess_zeroIntegrand] at h
  filter_upwards [h] with ω hω
  simpa [ElementaryIntegrand.itoIntegral, zeroIntegrand] using hω

/-- A constant level `c` with shedding rate `η c` and no noise solves the SDE from any time. -/
theorem isSolutionFrom_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    (η c : ℝ) (t₀ : ℝ≥0) :
    IsSolutionFrom P F W (fun _ ↦ η * c) η (fun y ↦ 0 * y) t₀ c (fun _ _ ↦ c) := by
  have hz : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) * c) = fun _ _ ↦ 0 := by simp
  refine ⟨isProgressive_const F c, ae_of_all _ fun _ ↦ continuous_const, fun t ↦ ?_,
    fun _ _ ↦ ae_of_all _ fun _ ↦ rfl, fun t _ ↦ ?_⟩
  · change IsItoApproximable P F (fun _ _ ↦ 0 * c) t
    rw [hz, ← toProcess_zeroIntegrand F]
    exact isItoApproximable_toProcess P _ t
  · change ∀ᵐ ω ∂P, c = c + (∫ u in (t₀ : ℝ)..t, (η * c - η * c)) +
      (itoIntegral P F W (fun _ _ ↦ 0 * c) t ω - itoIntegral P F W (fun _ _ ↦ 0 * c) t₀ ω)
    rw [hz]
    filter_upwards [itoIntegral_zero_ae hW hWF hInd t, itoIntegral_zero_ae hW hWF hInd t₀]
      with ω h1 h2
    simp [h1, h2]

/-- The level `x + κ (W t - W (min t t₀))` solves `dC = κ dW` (no drift, constant noise `κ`)
from level `x` at time `t₀`. -/
theorem isSolutionFrom_additive {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    (κ x : ℝ) (t₀ : ℝ≥0) :
    IsSolutionFrom P F W (fun _ ↦ 0) 0 (fun _ ↦ κ) t₀ x
      (fun t ω ↦ x + κ * (W t ω - W (min t t₀) ω)) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hito : ∀ t, itoIntegral P F W (fun _ _ ↦ κ) t =ᵐ[P] fun ω ↦ κ * W t ω - κ * W 0 ω := by
    intro t
    filter_upwards [itoIntegral_deterministic_eq hW hWF hInd (g := fun _ ↦ κ) contDiff_const t]
      with ω hω
    simpa using hω
  have hcont : ∀ ω, Continuous fun t ↦ x + κ * (W t ω - W (min t t₀) ω) := fun ω ↦
    continuous_const.add (continuous_const.mul
      ((hWc ω).sub ((hWc ω).comp (continuous_id.min continuous_const))))
  have hadapt : Adapted F fun t ω ↦ x + κ * (W t ω - W (min t t₀) ω) := fun t ↦
    measurable_const.add (measurable_const.mul
      ((hWF t).sub ((hWF (min t t₀)).mono (F.mono (min_le_left _ _)) le_rfl)))
  refine ⟨(hadapt.stronglyAdapted.isStronglyProgressive_of_continuous hcont).isProgressive,
    ae_of_all _ hcont, fun t ↦ ?_, fun t ht ↦ ae_of_all _ fun ω ↦ ?_, fun t ht ↦ ?_⟩
  · change IsItoApproximable P F (fun _ _ ↦ κ) t
    exact ⟨measurable_restrictIoc measurable_const t,
      fun n ↦ ElementaryIntegrand.riemann F (fun _ ↦ κ) t n,
      tendsto_integrandDist_riemann continuous_const t⟩
  · simp [min_eq_left ht]
  · change ∀ᵐ ω ∂P, x + κ * (W t ω - W (min t t₀) ω) = x +
      (∫ u in (t₀ : ℝ)..t, ((0 : ℝ) - 0 * (x + κ * (W u.toNNReal ω -
        W (min u.toNNReal t₀) ω)))) +
      (itoIntegral P F W (fun _ _ ↦ κ) t ω - itoIntegral P F W (fun _ _ ↦ κ) t₀ ω)
    filter_upwards [hito t, hito t₀] with ω h1 h2
    rw [h1, h2, min_eq_right ht]
    simp only [zero_mul, sub_zero, intervalIntegral.integral_zero, add_zero]
    ring

/-- A constant level with a positive net drift is not a solution. -/
theorem not_isSolutionFrom_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P) :
    ¬ IsSolutionFrom P F W (fun _ ↦ 1) 0 (fun y ↦ 0 * y) 0 0 (fun _ _ ↦ 0) := by
  intro h
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hz : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) * 0) = fun _ _ ↦ 0 := by simp
  have he := h.2.2.2.2 1 (zero_le_one)
  simp only [hz] at he
  obtain ⟨ω, hω, h1, h2⟩ := (he.and ((itoIntegral_zero_ae hW hWF hInd 1).and
    (itoIntegral_zero_ae hW hWF hInd 0))).exists
  simp [h1, h2] at hω

end DomainsTest.Biology.CancerGenomics.BiomarkerSheddingSDE
