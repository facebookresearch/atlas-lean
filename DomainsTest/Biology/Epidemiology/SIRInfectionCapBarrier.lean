/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRInfectionCapBarrier
public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for the barrier of the admissible and robust invariant sets of the SIR infection cap,
with `βmin = 1/2`, `βmax = 1`, `γ = 1/4` and `I_max = 3/10`, so that the thresholds are
`γ / βmin = 1/2` and `γ / βmax = 1/4`. Every test unfolds the definitions of this module and uses
only Mathlib and the base ICU model. Contact rates: the constants `1/2` and `1` (the two bounds)
are contact rates, the constants `1/4` and `2` are not, and neither is a non-measurable function
with values in `[1/2, 1]`. State space: the corners `(0, 0)` and `(7/10, 3/10)` belong to it, and
four points each violating one inequality do not. Trajectories: explicit trajectories of the
contact rate `0` (`S` constant, `I` exponentially decaying), from `S = 0` and from `I = 0`, and the
conservation of `S + I - (1/4) log S` along the contact rate `1`, also at `βmax = 2`. Admissible
set: `(3/5, 0)` and `(2/5, 3/10)` belong to it, `(7/10, 3/10)` (above the barrier, from
`log (7/5) < 2/5`) and `(-1/10, 0)` do not. Robust set: `(1/5, 3/10)` and `(3/5, 0)` belong to it,
`(2/5, 3/10)` (above the barrier of the robust set, from `log (8/5) < 3/5`) and `(-1/10, 0)` do not.
-/

@[expose] public section

open Real Set MeasureTheory Cardinal

namespace DomainsTest.Biology.Epidemiology.SIRInfectionCapBarrier

open Domains.Biology.Epidemiology.SIRInfectionCapBarrier
open Domains.Biology.Epidemiology.ICUConstrainedSIR (IsSolution IsAdmissible boundary threshold
  triangle firstIntegral exists_isSolution_const boundary_of_lt boundary_of_le)

/-! ### Contact rates -/

theorem isContactRate_min : IsContactRate (1 / 2) 1 fun _ => 1 / 2 :=
  ⟨measurable_const, fun _ => le_rfl, fun _ => by norm_num⟩

theorem isContactRate_max : IsContactRate (1 / 2) 1 fun _ => 1 :=
  ⟨measurable_const, fun _ => by norm_num, fun _ => le_rfl⟩

/-- Constants below `βmin` or above `βmax` are not contact rates. -/
example : ¬ IsContactRate (1 / 2) 1 (fun _ => 1 / 4) ∧ ¬ IsContactRate (1 / 2) 1 (fun _ => 2) :=
  ⟨fun h => by have := h.lower 0; norm_num at this,
    fun h => by have := h.upper 0; norm_num at this⟩

/-- `ℝ` has a subset that is not Borel measurable (the Borel sets have the cardinality of the
continuum). -/
theorem exists_not_measurableSet : ∃ s : Set ℝ, ¬ MeasurableSet s := by
  by_contra! h
  have hgen : ∀ t : Set ℝ, @MeasurableSet ℝ (MeasurableSpace.generateFrom (range Iio)) t := by
    rw [← borel_eq_generateFrom_Iio ℝ, ← BorelSpace.measurable_eq]
    exact h
  have hu : {t : Set ℝ | @MeasurableSet ℝ (MeasurableSpace.generateFrom (range Iio)) t} =
      Set.univ := eq_univ_of_forall hgen
  have hle := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := range (Iio : ℝ → Set ℝ)) (Cardinal.mk_range_le.trans Cardinal.mk_real.le)
  rw [hu, Cardinal.mk_univ, Cardinal.mk_set, Cardinal.mk_real] at hle
  exact (Cardinal.cantor 𝔠).not_ge hle

/-- A non-measurable function with values in `[1/2, 1]` is not a contact rate. -/
example : ∃ b : ℝ → ℝ, (∀ t, b t ∈ Icc (1 / 2 : ℝ) 1) ∧ ¬ IsContactRate (1 / 2) 1 b := by
  classical
  obtain ⟨s, hs⟩ := exists_not_measurableSet
  refine ⟨s.piecewise (fun _ => 1) (fun _ => 1 / 2), fun t => ?_, fun h => hs ?_⟩
  · by_cases ht : t ∈ s <;> simp [Set.piecewise, ht] <;> norm_num
  · have hpre := h.measurable (measurableSet_singleton (1 : ℝ))
    convert hpre using 1
    ext t
    by_cases ht : t ∈ s <;> simp [Set.piecewise, ht]

/-! ### State space -/

example : ((0 : ℝ), (0 : ℝ)) ∈ stateSpace (3 / 10) ∧
    ((7 : ℝ) / 10, (3 : ℝ) / 10) ∈ stateSpace (3 / 10) := by
  norm_num [stateSpace]

example : ((-1 : ℝ) / 10, (1 : ℝ) / 5) ∉ stateSpace (3 / 10) ∧
    ((1 : ℝ) / 5, (-1 : ℝ) / 10) ∉ stateSpace (3 / 10) ∧
    ((4 : ℝ) / 5, (1 : ℝ) / 4) ∉ stateSpace (3 / 10) ∧
    ((1 : ℝ) / 10, (2 : ℝ) / 5) ∉ stateSpace (3 / 10) := by
  norm_num [stateSpace]

/-! ### Trajectories -/

/-- `∫₀ᵗ -γ c e^{-γ τ} dτ = c e^{-γ t} - c`. -/
theorem integral_decay (γ c t : ℝ) :
    ∫ τ in (0 : ℝ)..t, -(γ * (c * exp (-(γ * τ)))) = c * exp (-(γ * t)) - c := by
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun τ => c * exp (-(γ * τ)))
      (-(γ * (c * exp (-(γ * x))))) x := fun x _ => by
    have := HasDerivAt.const_mul c (HasDerivAt.exp (HasDerivAt.neg
      (HasDerivAt.const_mul γ (hasDerivAt_id' x))))
    convert this using 1
    simp only [Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun τ => -(γ * (c * exp (-(γ * τ))))).intervalIntegrable _ _)]
  simp

/-- With contact rate `0`, `S ≡ s` and `I(t) = c e^{-γ t}` form a trajectory. -/
theorem isTrajectory_zero_rate (βmax γ s c : ℝ) :
    IsTrajectory βmax γ (fun _ => 0) (fun _ => s) (fun t => c * exp (-(γ * t))) := by
  unfold IsTrajectory
  have hc : Continuous fun t : ℝ => c * exp (-(γ * t)) := by fun_prop
  refine ⟨continuousOn_const, hc.continuousOn, fun t _ => ?_, fun t _ => ?_⟩
  · simp
  · change c * exp (-(γ * t)) = c * exp (-(γ * 0)) + ∫ τ in (0 : ℝ)..t,
      ((βmax - (βmax - 0)) * s * (c * exp (-(γ * τ))) - γ * (c * exp (-(γ * τ))))
    have h : EqOn (fun τ : ℝ => (βmax - (βmax - 0)) * s * (c * exp (-(γ * τ))) -
        γ * (c * exp (-(γ * τ)))) (fun τ => -(γ * (c * exp (-(γ * τ))))) (uIcc 0 t) :=
      fun τ _ => by ring
    rw [intervalIntegral.integral_congr h, integral_decay]
    simp

/-- From `S = 0`, `S ≡ 0` and `I(t) = c e^{-γ t}` form a trajectory of any contact rate. -/
theorem isTrajectory_susceptible_zero (βmax γ c : ℝ) (b : ℝ → ℝ) :
    IsTrajectory βmax γ b (fun _ => 0) (fun t => c * exp (-(γ * t))) := by
  unfold IsTrajectory
  have hc : Continuous fun t : ℝ => c * exp (-(γ * t)) := by fun_prop
  refine ⟨continuousOn_const, hc.continuousOn, fun t _ => ?_, fun t _ => ?_⟩
  · simp
  · have h : EqOn (fun τ : ℝ => (βmax - (βmax - b τ)) * 0 * (c * exp (-(γ * τ))) -
        γ * (c * exp (-(γ * τ)))) (fun τ => -(γ * (c * exp (-(γ * τ))))) (uIcc 0 t) :=
      fun τ _ => by ring
    rw [intervalIntegral.integral_congr h, integral_decay]
    simp

/-- From `I = 0`, the constant state is a trajectory of any contact rate. -/
theorem isTrajectory_infected_zero (βmax γ s : ℝ) (b : ℝ → ℝ) :
    IsTrajectory βmax γ b (fun _ => s) (fun _ => 0) := by
  unfold IsTrajectory
  exact ⟨continuousOn_const, continuousOn_const, fun t _ => by simp, fun t _ => by simp⟩

/-- Along the contact rate `1` (with `βmax = 1`, `γ = 1/4`), `S + I - (1/4) log S` is
conserved. -/
example (S I : ℝ → ℝ) (h : IsTrajectory 1 (1 / 4) (fun _ => 1) S I) (hS0 : 0 < S 0) (t : ℝ)
    (ht : 0 ≤ t) : S t + I t - 1 / 4 * log (S t) = S 0 + I 0 - 1 / 4 * log (S 0) := by
  have h' : IsSolution 1 (1 / 4) (fun _ => 1 - 1) S I := h
  have := h'.firstIntegral_eq_of_const (by norm_num) (by norm_num) hS0 ht
  have hth : threshold 1 (1 / 4) (1 - 1) = 1 / 4 := by norm_num [threshold]
  rw [hth] at this
  simpa [firstIntegral] using this

/-- Along the contact rate `1` with `βmax = 2`, `S + I - (1/4) log S` is again conserved: a
trajectory depends on the contact rate only, not on `βmax`. -/
example (S I : ℝ → ℝ) (h : IsTrajectory 2 (1 / 4) (fun _ => 1) S I) (hS0 : 0 < S 0) (t : ℝ)
    (ht : 0 ≤ t) : S t + I t - 1 / 4 * log (S t) = S 0 + I 0 - 1 / 4 * log (S 0) := by
  have h' : IsSolution 2 (1 / 4) (fun _ => 2 - 1) S I := h
  have := h'.firstIntegral_eq_of_const (by norm_num) (by norm_num) hS0 ht
  have hth : threshold 2 (1 / 4) (2 - 1) = 1 / 4 := by norm_num [threshold]
  rw [hth] at this
  simpa [firstIntegral] using this

/-! ### The admissible set -/

theorem isAdmissible_of_isContactRate {b : ℝ → ℝ} (hb : IsContactRate (1 / 2) 1 b) :
    IsAdmissible (1 - 1 / 2) fun t => 1 - b t :=
  ⟨measurable_const.sub hb.measurable, fun t => by linarith [hb.upper t],
    fun t => by linarith [hb.lower t]⟩

/-- `(3/5, 0)` is admissible: it is an equilibrium. -/
example : ((3 : ℝ) / 5, (0 : ℝ)) ∈ admissibleSet (1 / 2) 1 (1 / 4) (3 / 10) :=
  ⟨by norm_num [stateSpace], _, isContactRate_min, _, _,
    isTrajectory_infected_zero 1 (1 / 4) (3 / 5) _, rfl, rfl, fun _ _ => by norm_num⟩

/-- `(2/5, 3/10)` is admissible: `2/5 < γ / βmin = 1/2`, so under the contact rate `1/2` the
infectives do not increase. -/
example : ((2 : ℝ) / 5, (3 : ℝ) / 10) ∈ admissibleSet (1 / 2) 1 (1 / 4) (3 / 10) := by
  obtain ⟨S, I, h, hS, hI⟩ :=
    exists_isSolution_const (β := 1) (by norm_num : (0 : ℝ) ≤ 1 / 4) (1 - 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (0 : ℝ) ≤ 3 / 10)
  refine ⟨by norm_num [stateSpace], _, isContactRate_min, S, I, h, hS, hI, fun t ht => ?_⟩
  have hu : IsAdmissible (1 - 1 / 2) fun _ => (1 : ℝ) - 1 / 2 :=
    ⟨measurable_const, fun _ => by norm_num, fun _ => le_rfl⟩
  refine h.le_of_le_boundary hu (by norm_num) (by norm_num) (by rw [hS]; norm_num)
    (by rw [hI]; norm_num) (by norm_num) (fun _ => le_rfl) ?_ ht
  rw [hS, hI, show threshold 1 (1 / 4) (1 - 1 / 2) = 1 / 2 by norm_num [threshold],
    boundary_of_lt (by norm_num)]

/-- `(7/10, 3/10)` is not admissible: it lies above the barrier, since `log (7/5) < 2/5`. -/
example : ((7 : ℝ) / 10, (3 : ℝ) / 10) ∉ admissibleSet (1 / 2) 1 (1 / 4) (3 / 10) := by
  rintro ⟨-, b, hb, S, I, h, hS, hI, hcap⟩
  simp only at hS hI
  have hlog := log_lt_sub_one_of_pos (x := 7 / 5) (by norm_num) (by norm_num)
  obtain ⟨t, ht, hlt⟩ := IsSolution.exists_lt_of_boundary_lt (isAdmissible_of_isContactRate hb)
    (by norm_num) (by norm_num) h (by rw [hS, hI]; norm_num [triangle]) (by
      rw [hS, hI, show threshold 1 (1 / 4) (1 - 1 / 2) = 1 / 2 by norm_num [threshold],
        boundary_of_le (iM := 3 / 10) (show (1 : ℝ) / 2 ≤ 7 / 10 by norm_num),
        show (7 : ℝ) / 10 / (1 / 2) = 7 / 5 by norm_num]
      linarith)
  exact (hcap t ht).not_gt hlt

example : ((-1 : ℝ) / 10, (0 : ℝ)) ∉ admissibleSet (1 / 2) 1 (1 / 4) (3 / 10) := by
  rintro ⟨hx, -⟩
  norm_num [stateSpace] at hx

/-! ### The robust set -/

/-- `(1/5, 3/10)` is robust: `1/5 < γ / βmax = 1/4`, so under every contact rate the
infectives do not increase. -/
example : ((1 : ℝ) / 5, (3 : ℝ) / 10) ∈ robustSet (1 / 2) 1 (1 / 4) (3 / 10) := by
  refine ⟨by norm_num [stateSpace], fun b hb S I h hS hI t ht => ?_⟩
  refine IsSolution.le_of_le_boundary (isAdmissible_of_isContactRate hb) (by norm_num)
    (by norm_num) h (by rw [hS]; norm_num) (by rw [hI]; norm_num) one_pos
    (fun t => by linarith [hb.upper t]) ?_ ht
  rw [hS, hI, show threshold 1 (1 / 4) 0 = 1 / 4 by norm_num [threshold],
    boundary_of_lt (by norm_num)]

/-- `(3/5, 0)` is robust: from `I = 0` every trajectory keeps `I = 0`. -/
example : ((3 : ℝ) / 5, (0 : ℝ)) ∈ robustSet (1 / 2) 1 (1 / 4) (3 / 10) := by
  refine ⟨by norm_num [stateSpace], fun b hb S I h hS hI t ht => ?_⟩
  have h' : IsSolution 1 (1 / 4) (fun t => 1 - b t) S I := h
  rw [h'.i_eq_mul_exp (isAdmissible_of_isContactRate hb) ht, hI]
  norm_num

/-- `(2/5, 3/10)` is not robust: under the contact rate `1` the trajectory breaches the cap,
since `log (8/5) < 3/5`. -/
example : ((2 : ℝ) / 5, (3 : ℝ) / 10) ∉ robustSet (1 / 2) 1 (1 / 4) (3 / 10) := by
  rintro ⟨-, hall⟩
  obtain ⟨S, I, h, hS, hI⟩ :=
    exists_isSolution_const (β := 1) (by norm_num : (0 : ℝ) ≤ 1 / 4) (1 - 1)
      (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (0 : ℝ) ≤ 3 / 10)
  have hcap := hall _ isContactRate_max S I h hS hI
  have hu : IsAdmissible (1 - 1) fun _ => (1 : ℝ) - 1 :=
    ⟨measurable_const, fun _ => by norm_num, fun _ => le_rfl⟩
  have hlog := log_lt_sub_one_of_pos (x := 8 / 5) (by norm_num) (by norm_num)
  obtain ⟨t, ht, hlt⟩ := h.exists_lt_of_boundary_lt hu (by norm_num) (by norm_num)
    (by rw [hS, hI]; norm_num [triangle]) (by
      rw [hS, hI, show threshold 1 (1 / 4) (1 - 1) = 1 / 4 by norm_num [threshold],
        boundary_of_le (iM := 3 / 10) (show (1 : ℝ) / 4 ≤ 2 / 5 by norm_num),
        show (2 : ℝ) / 5 / (1 / 4) = 8 / 5 by norm_num]
      linarith)
  exact (hcap t ht).not_gt hlt

example : ((-1 : ℝ) / 10, (0 : ℝ)) ∉ robustSet (1 / 2) 1 (1 / 4) (3 / 10) := by
  rintro ⟨hx, -⟩
  norm_num [stateSpace] at hx

end DomainsTest.Biology.Epidemiology.SIRInfectionCapBarrier
