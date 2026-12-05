/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.DecoratedAgeOfInfection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.NormNum

/-!
# Tests for the decorated age-of-infection model

* Values of `susceptible`, `forceOfInfection` and `inflow` for `n(t, a) = t e^{-a}` and
  `τ(a) = e^{-2 a}`: `S(1/2) = 1/2`, the force of infection `1` at time `3` and the inflow `1/12`
  at time `1/2`; `S = 1` for a density that is not integrable.
* `IsAdmissible`: the parameters `(1/2, e^{-a}, 2 e^{-3 a})`, the endpoints `x₀ = 0` and `x₀ = 1`
  with `τ = 0`, and an age density that vanishes beyond age `1`; the failures `x₀ = -1`,
  `x₀ = 2`, the density `3 e^{-a} - 4 e^{-2 a}` of mass `1` that is negative at age `0`, a density
  that is negative at age `0` only, densities of mass `2` and `1/2`, the infection rate `-e^{-a}`,
  a rate that is negative at age `0` only, the rate `1`, which is not integrable, and the rate
  `1 / a` on `(0, 1]`, which is integrable on `(1, ∞)` but not on `(0, ∞)`.
* `nE x₀`, the profile `x₀ e^{-(a - t)}` for `t ≤ a` and `0` for `a < t`: it solves the model
  without transmission for every `x₀`, and with `x₀ = 1` and `τ = 1`, where nobody is
  susceptible; the zero density solves it with `x₀ = 0`.
* Non-solutions that fail one clause of `IsSolution`: the initial profile (`x₀ = 1/3` against
  `nE (1/2)`), the inflow (`x₀ = 1/2` and `τ = 1`, inflow `1/4`), the characteristic identity (a
  profile that does not move with age), the integrability of the age profile at time `0` (the
  transported constant `1`, on `[0, 0]`) and the integrability of `n(0, ·) τ` (`nE 1` with
  `τ(a) = e^{a} / a`, on `[0, 0]`).
* Occupation probabilities of a deterministic life cycle under a Dirac measure and of the SIR life
  cycle with an exponential jump time of rate `2`, also at the age `-1`, where
  `occupancy_sirLifeCycle` does not apply; values of `sirOccupancy` and `sirLifeCycle`; the
  compartment sizes `1/3`, `2/3` and `e^{-1}` of `n(t, a) = e^{-a}` and `e^{-1}/4` of `nE (1/2)`
  at time `1`; conservation of the population.
* The SIR results along `nE (1/2)` without transmission (`S' = 0`, `I' = -I` and `R' = I` on
  `[0, 2]`, and the shifted SIR system), and `S = 0` along `nE 1`.
-/

@[expose] public section

open MeasureTheory Set Real ProbabilityTheory

namespace DomainsTest.Biology.Epidemiology.DecoratedAgeOfInfection

open Domains.Biology.Epidemiology Domains.Biology.Epidemiology.DecoratedAgeOfInfection

/-! ### Integrals of exponentials -/

/-- `a ↦ e^{-b a}` is integrable on `(0, ∞)` for `b > 0`. -/
theorem integrableOn_exp_mul {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun a : ℝ => exp (-(b * a))) (Ioi 0) := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hb

/-- `∫_0^∞ e^{-b a} da = 1 / b` for `b > 0`. -/
theorem integral_exp_mul {b : ℝ} (hb : 0 < b) : ∫ a in Ioi (0 : ℝ), exp (-(b * a)) = 1 / b := by
  have h := integral_exp_mul_Ioi (a := -b) (by linarith) 0
  simp only [mul_zero, exp_zero, neg_mul] at h
  rw [h]
  field_simp

/-! ### Susceptibles, force of infection and inflow -/

/-- With `n(t, a) = t e^{-a}`, `S(1/2) = 1 - 1/2`. -/
example : susceptible (fun t a => t * exp (-a)) (1 / 2) = 1 / 2 := by
  simp only [susceptible, integral_const_mul, integral_exp_neg_Ioi_zero]
  norm_num

/-- A density that is not integrable on `(0, ∞)` gives `S = 1` (Lean's junk integral `0`). -/
example : susceptible (fun _ _ => 1) 0 = 1 := by
  have : ¬ IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
    simp [integrableOn_const_iff, Real.volume_Ioi]
  simp [susceptible, integral_undef this]

/-- With `n(t, a) = t e^{-a}` and `τ(a) = e^{-2 a}`, the force of infection at time `3` is
`3 ∫_0^∞ e^{-3 a} da = 1`. -/
example : forceOfInfection (fun a => exp (-(2 * a))) (fun t a => t * exp (-a)) 3 = 1 := by
  unfold forceOfInfection
  have : ∀ a : ℝ, 3 * exp (-a) * exp (-(2 * a)) = 3 * exp (-(3 * a)) := by
    intro a
    rw [mul_assoc, ← exp_add]
    ring_nf
  simp only [this, integral_const_mul, integral_exp_mul (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- With `n(t, a) = t e^{-a}` and `τ(a) = e^{-2 a}`, the inflow at time `1/2` is
`S(1/2) · (1/2) (1/3) = (1/2) (1/6) = 1/12`. -/
example : inflow (fun a => exp (-(2 * a))) (fun t a => t * exp (-a)) (1 / 2) = 1 / 12 := by
  unfold inflow susceptible forceOfInfection
  have : ∀ a : ℝ, 1 / 2 * exp (-a) * exp (-(2 * a)) = 1 / 2 * exp (-(3 * a)) := by
    intro a
    rw [mul_assoc, ← exp_add]
    ring_nf
  simp only [this, integral_const_mul, integral_exp_mul (by norm_num : (0 : ℝ) < 3),
    integral_exp_neg_Ioi_zero]
  norm_num

/-! ### Admissible parameters -/

/-- The parameters `x₀ = 1/2`, `g(a) = e^{-a}` and `τ(a) = 2 e^{-3 a}` are admissible. -/
theorem isAdmissible_exp : IsAdmissible (1 / 2) (fun a => exp (-a))
    (fun a => 2 * exp (-(3 * a))) where
  x₀_nonneg := by norm_num
  x₀_le_one := by norm_num
  g_nonneg _ _ := (exp_pos _).le
  integral_g := integral_exp_neg_Ioi_zero
  τ_nonneg _ _ := by positivity
  integrableOn_τ := (integrableOn_exp_mul (by norm_num)).const_mul 2

/-- The endpoints `x₀ = 0` and `x₀ = 1` are admissible, with `τ = 0`. -/
example : IsAdmissible 0 (fun a => exp (-a)) (fun _ => 0) ∧
    IsAdmissible 1 (fun a => exp (-a)) (fun _ => 0) :=
  ⟨⟨le_rfl, zero_le_one, fun _ _ => (exp_pos _).le, integral_exp_neg_Ioi_zero,
      fun _ _ => le_rfl, integrableOn_zero⟩,
    ⟨zero_le_one, le_rfl, fun _ _ => (exp_pos _).le, integral_exp_neg_Ioi_zero,
      fun _ _ => le_rfl, integrableOn_zero⟩⟩

/-- An age density that vanishes beyond age `1`: the indicator of `(0, 1]`. -/
example : IsAdmissible 1 ((Ioc 0 1).indicator fun _ => 1) (fun _ => 0) where
  x₀_nonneg := zero_le_one
  x₀_le_one := le_rfl
  g_nonneg a _ := by
    by_cases ha : a ∈ Ioc (0 : ℝ) 1 <;> simp [ha]
  integral_g := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
    simp
  τ_nonneg _ _ := le_rfl
  integrableOn_τ := integrableOn_zero

/-- `x₀ = -1` is not admissible. -/
example : ¬ IsAdmissible (-1) (fun a => exp (-a)) (fun _ => 0) := fun h => by
  linarith [h.x₀_nonneg]

/-- `x₀ = 2` is not admissible. -/
example : ¬ IsAdmissible 2 (fun a => exp (-a)) (fun _ => 0) := fun h => by
  linarith [h.x₀_le_one]

/-- `g(a) = 3 e^{-a} - 4 e^{-2 a}` has mass `1` but `g(0) = -1`. -/
example : (∫ a in Ioi (0 : ℝ), (3 * exp (-a) - 4 * exp (-(2 * a)))) = 1 ∧
    ¬ IsAdmissible (1 / 2) (fun a => 3 * exp (-a) - 4 * exp (-(2 * a))) (fun _ => 0) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [integral_sub ((integrableOn_exp_neg_Ioi 0).const_mul 3)
      ((integrableOn_exp_mul (by norm_num)).const_mul 4), integral_const_mul, integral_const_mul,
      integral_exp_neg_Ioi_zero, integral_exp_mul (by norm_num)]
    norm_num
  · have := h.g_nonneg 0 le_rfl
    norm_num at this

/-- A density that is negative at age `0` only is not admissible. -/
example : ¬ IsAdmissible (1 / 2) (fun a => if a = 0 then -1 else exp (-a)) (fun _ => 0) :=
  fun h => by
    have := h.g_nonneg 0 le_rfl
    norm_num at this

/-- `g(a) = 2 e^{-a}` has mass `2`. -/
example : ¬ IsAdmissible (1 / 2) (fun a => 2 * exp (-a)) (fun _ => 0) := fun h => by
  have := h.integral_g
  rw [integral_const_mul, integral_exp_neg_Ioi_zero] at this
  norm_num at this

/-- `g(a) = e^{-a} / 2` has mass `1/2`. -/
example : ¬ IsAdmissible (1 / 2) (fun a => exp (-a) / 2) (fun _ => 0) := fun h => by
  have := h.integral_g
  rw [integral_div, integral_exp_neg_Ioi_zero] at this
  norm_num at this

/-- A negative infection rate `τ(a) = -e^{-a}` is not admissible. -/
example : ¬ IsAdmissible (1 / 2) (fun a => exp (-a)) (fun a => -exp (-a)) := fun h => by
  have := h.τ_nonneg 0 le_rfl
  have h1 := exp_pos (-0 : ℝ)
  linarith

/-- An infection rate that is negative at age `0` only is not admissible. -/
example : ¬ IsAdmissible (1 / 2) (fun a => exp (-a)) (fun a => if a = 0 then -1 else 0) :=
  fun h => by
    have := h.τ_nonneg 0 le_rfl
    norm_num at this

/-- The constant infection rate `τ = 1` is not integrable on `(0, ∞)`. -/
example : ¬ IsAdmissible (1 / 2) (fun a => exp (-a)) (fun _ => 1) := fun h => by
  have := h.integrableOn_τ
  simp [integrableOn_const_iff, Real.volume_Ioi] at this

/-- The rate `τ(a) = 1 / a` on `(0, 1]` and `0` beyond is nonnegative and integrable on `(1, ∞)`,
but not on `(0, ∞)`. -/
example : ¬ IsAdmissible (1 / 2) (fun a => exp (-a)) (fun a => if a ≤ 1 then a⁻¹ else 0) :=
  fun h => by
    have h1 : IntegrableOn (fun a : ℝ => a⁻¹) (Ioc 0 1) :=
      (h.integrableOn_τ.mono_set Ioc_subset_Ioi_self).congr_fun
        (fun a ha => by simp [ha.2]) measurableSet_Ioc
    have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h1
    rw [intervalIntegrable_inv_iff] at h2
    norm_num at h2

/-- The age density of admissible parameters is integrable. -/
example : IntegrableOn (fun a : ℝ => exp (-a)) (Ioi 0) := isAdmissible_exp.integrableOn_g

/-! ### Solutions without new infections -/

/-- The transported profile `x₀ e^{-(a - t)}` for `t ≤ a`, and `0` for `a < t`. -/
noncomputable def nE (x₀ t a : ℝ) : ℝ :=
  if t ≤ a then x₀ * exp (-(a - t)) else 0

/-- `nE x₀ t` is the indicator of `[t, ∞)` times `x₀ e^{t} e^{-a}`. -/
theorem nE_eq_indicator (x₀ t : ℝ) :
    nE x₀ t = (Ici t).indicator fun a => x₀ * exp t * exp (-a) := by
  ext a
  by_cases ha : t ≤ a
  · simp only [nE, ha, ↓reduceIte, indicator_of_mem (show a ∈ Ici t from ha)]
    rw [mul_assoc, ← exp_add]
    ring_nf
  · simp [nE, ha]

/-- `nE x₀ t` is integrable on `(0, ∞)`. -/
theorem integrableOn_nE (x₀ t : ℝ) : IntegrableOn (nE x₀ t) (Ioi 0) := by
  rw [nE_eq_indicator]
  exact ((integrableOn_exp_neg_Ioi 0).const_mul (x₀ * exp t)).indicator measurableSet_Ici

/-- `∫_0^∞ nE x₀ t a da = x₀` for `t ≥ 0`. -/
theorem integral_nE (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) : ∫ a in Ioi 0, nE x₀ t a = x₀ := by
  rw [nE_eq_indicator, setIntegral_indicator measurableSet_Ici]
  have hset : ∫ a in Ioi 0 ∩ Ici t, x₀ * exp t * exp (-a) =
      ∫ a in Ioi t, x₀ * exp t * exp (-a) := by
    rcases ht.eq_or_lt with h0 | hpos
    · rw [← h0, inter_eq_left.2 Ioi_subset_Ici_self]
    · rw [inter_eq_right.2 (Ici_subset_Ioi.2 hpos), integral_Ici_eq_integral_Ioi]
  rw [hset, integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← exp_add]
  simp

/-- `nE x₀` solves the model on `[0, T]` with age density `e^{-a}` whenever its inflow vanishes
at the times `0 < t ≤ T` and `a ↦ nE x₀ t a τ(a)` is integrable at the times of `[0, T]`. -/
theorem isSolution_nE {T x₀ : ℝ} {τ : ℝ → ℝ} (hb : ∀ t, 0 < t → t ≤ T → inflow τ (nE x₀) t = 0)
    (hτ : ∀ t, 0 ≤ t → t ≤ T → IntegrableOn (fun a => nE x₀ t a * τ a) (Ioi 0)) :
    IsSolution T x₀ (fun a => exp (-a)) τ (nE x₀) where
  transport :=
    { initial := fun a ha => by simp [nE, ha]
      boundary := fun t ht hT => by
        rw [hb t ht hT]
        simp [nE, not_le.2 ht]
      integrable := fun _ _ _ _ _ => intervalIntegrable_const
      characteristic := fun t a h _ _ _ _ hh => by
        simp only [McKendrickVonFoerster.charIntegral, intervalIntegral.integral_zero, add_zero]
        by_cases hta : t ≤ a
        · simp only [nE, hta, show t - h ≤ a - h by linarith, ↓reduceIte]
          ring_nf
        · simp only [nE, hta, show ¬ t - h ≤ a - h by intro h'; exact hta (by linarith),
            ↓reduceIte] }
  integrableOn t _ _ := integrableOn_nE x₀ t
  integrableOn_mul := hτ

/-- Without transmission (`τ = 0`), `nE x₀` solves the model on every `[0, T]`: a non-vacuity
witness with `x₀ = 1/2`. -/
theorem isSolution_nE_zero (T x₀ : ℝ) : IsSolution T x₀ (fun a => exp (-a)) (fun _ => 0) (nE x₀) :=
  isSolution_nE (fun _ _ _ => by simp [inflow, forceOfInfection]) (fun _ _ _ => by simp)

/-- With `x₀ = 1` nobody is susceptible, so even the constant infection rate `τ = 1` creates no
inflow and `nE 1` solves the model. -/
theorem isSolution_nE_one (T : ℝ) : IsSolution T 1 (fun a => exp (-a)) (fun _ => 1) (nE 1) :=
  isSolution_nE (fun t ht _ => by simp [inflow, susceptible, integral_nE 1 ht.le])
    (fun t _ _ => by simpa using integrableOn_nE 1 t)

/-- The zero density solves the model with `x₀ = 0` for any `g` and `τ`. -/
example (T : ℝ) (g τ : ℝ → ℝ) : IsSolution T 0 g τ (fun _ _ => 0) where
  transport :=
    { initial := fun _ _ => by simp
      boundary := fun _ _ _ => by simp [inflow, forceOfInfection]
      integrable := fun _ _ _ _ _ => intervalIntegrable_const
      characteristic := fun _ _ _ _ _ _ _ _ => by simp [McKendrickVonFoerster.charIntegral] }
  integrableOn _ _ _ := integrableOn_zero
  integrableOn_mul _ _ _ := by simp

/-- The wrong initial fraction: `nE (1/2)` starts from `(1/2) e^{-a}`, not `(1/3) e^{-a}`. -/
example : ¬ IsSolution 1 (1 / 3) (fun a => exp (-a)) (fun _ => 0) (nE (1 / 2)) := fun h => by
  have := h.transport.initial 0 le_rfl
  norm_num [nE] at this

/-- The boundary condition fails: with `x₀ = 1/2` and `τ = 1` the inflow is
`(1 - 1/2) · (1/2) = 1/4`, but `nE (1/2)` has no newly infected individuals. -/
example : ¬ IsSolution 1 (1 / 2) (fun a => exp (-a)) (fun _ => 1) (nE (1 / 2)) := fun h => by
  have := h.transport.boundary 1 one_pos le_rfl
  simp only [inflow, susceptible, forceOfInfection, mul_one, integral_nE _ zero_le_one] at this
  norm_num [nE] at this

/-- The characteristic identity fails for a profile `x₀ e^{-a}` that does not move with age. -/
example : ¬ IsSolution 2 (1 / 2) (fun a => exp (-a)) (fun _ => 0)
    (fun t a => if t ≤ a then 1 / 2 * exp (-a) else 0) := fun h => by
  have := h.transport.characteristic 1 2 1 zero_le_one one_le_two zero_le_two zero_le_one
    (by norm_num)
  norm_num [McKendrickVonFoerster.charIntegral] at this

/-- The age profile `1` at time `0` is not integrable, so the transported constant profile is not
a solution on `[0, 0]`. -/
example : ¬ IsSolution 0 1 (fun _ => 1) (fun _ => 0) (fun t a => if t ≤ a then 1 else 0) :=
  fun h => by
    have h0 := h.integrableOn 0 le_rfl le_rfl
    have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) :=
      h0.congr_fun (fun a ha => by simp [le_of_lt (mem_Ioi.1 ha)]) measurableSet_Ioi
    simp [integrableOn_const_iff, Real.volume_Ioi] at this

/-- The infection pressure `e^{-a} · e^{a} / a = 1 / a` is not integrable at time `0`, so `nE 1`
with `τ(a) = e^{a} / a` is not a solution on `[0, 0]`, although its inflow vanishes. -/
example : ¬ IsSolution 0 1 (fun a => exp (-a)) (fun a => exp a * a⁻¹) (nE 1) := fun h => by
  have h0 := h.integrableOn_mul 0 le_rfl le_rfl
  have : IntegrableOn (fun a : ℝ => a⁻¹) (Ioi 0) := by
    refine h0.congr_fun (fun a ha => ?_) measurableSet_Ioi
    simp only [nE, le_of_lt (mem_Ioi.1 ha), ↓reduceIte, sub_zero, one_mul]
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  exact not_integrableOn_Ioi_inv this

/-! ### Consequences along `nE` -/

example (t a : ℝ) (ht : 0 ≤ t) (hT : t ≤ 3) (hta : t ≤ a) :
    nE (1 / 2) t a = 1 / 2 * exp (-(a - t)) :=
  (isSolution_nE_zero 3 (1 / 2)).eq_initial ht hT hta

example : susceptible (nE (1 / 2)) 0 = 1 / 2 := by
  rw [(isSolution_nE_zero 1 (1 / 2)).susceptible_zero ⟨by norm_num, by norm_num,
    fun _ _ => (exp_pos _).le, integral_exp_neg_Ioi_zero, fun _ _ => le_rfl, integrableOn_zero⟩
    zero_le_one]
  norm_num

/-! ### Life cycles and compartment sizes -/

/-- There are two SIR compartments. -/
example : Fintype.card SIRCompartment = 2 := rfl

/-- A deterministic life cycle under the Dirac measure: compartment `true` before age `1`. -/
example : occupancy (Measure.dirac ()) (fun a (_ : Unit) => decide (a < 1)) (1 / 2) true = 1 := by
  norm_num [occupancy]

example : occupancy (Measure.dirac ()) (fun a (_ : Unit) => decide (a < 1)) 2 true = 0 := by
  norm_num [occupancy]

example : occupancy (Measure.dirac ()) (fun a (_ : Unit) => decide (a < 1)) 2 false = 1 := by
  norm_num [occupancy]

example (a : ℝ) :
    ∑ i, occupancy (Measure.dirac ()) (fun a (_ : Unit) => decide (a < 1)) a i = 1 :=
  sum_occupancy _ fun _ => MeasurableSet.of_discrete

example (a : ℝ) (i : Bool) :
    0 ≤ occupancy (Measure.dirac ()) (fun a (_ : Unit) => decide (a < 1)) a i :=
  occupancy_nonneg _ _ _ _

/-- The SIR occupation probabilities at age `0` and at age `1` with `γ = 2`. -/
example : sirOccupancy 2 0 .infective = 1 ∧ sirOccupancy 2 0 .removed = 0 := by
  simp [sirOccupancy]

example : sirOccupancy 2 1 .infective = exp (-2) ∧ sirOccupancy 2 1 .removed = 1 - exp (-2) := by
  simp [sirOccupancy]

example (γ a : ℝ) : ∑ i, sirOccupancy γ a i = 1 := sum_sirOccupancy γ a

/-- The SIR life cycle with jump time `1`: infective before age `1`, removed from age `1` on. -/
example : sirLifeCycle (fun _ : Unit => 1) (1 / 2) () = .infective := by
  norm_num [sirLifeCycle]

example : sirLifeCycle (fun _ : Unit => 1) 1 () = .removed := by
  simp [sirLifeCycle]

example : sirLifeCycle (fun _ : Unit => 1) 2 () = .removed := by
  norm_num [sirLifeCycle]

/-- An exponential jump time of rate `2`, realized as the identity under `expMeasure 2`. -/
example : occupancy (expMeasure 2) (sirLifeCycle id) 1 .infective = exp (-2) := by
  rw [occupancy_sirLifeCycle (γ := 2) (by norm_num) measurable_id (by simp) zero_le_one]
  simp [sirOccupancy]

example : occupancy (expMeasure 2) (sirLifeCycle id) 1 .removed = 1 - exp (-2) := by
  rw [occupancy_sirLifeCycle (γ := 2) (by norm_num) measurable_id (by simp) zero_le_one]
  simp [sirOccupancy]

/-- At the negative age `-1` the jump has not happened, so `R` is empty, while
`sirOccupancy 2 (-1) removed = 1 - e^{2}`: the hypothesis `0 ≤ a` of `occupancy_sirLifeCycle` is
needed. -/
example : occupancy (expMeasure 2) (sirLifeCycle id) (-1) .removed = 0 ∧
    sirOccupancy 2 (-1) .removed ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
    have hset : {ω : ℝ | sirLifeCycle id (-1) ω = .removed} = Iic (-1) := by
      ext ω
      simp [sirLifeCycle]
    have hcdf := cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 2) (-1)
    rw [cdf_eq_real] at hcdf
    rw [occupancy, hset, hcdf]
    norm_num
  · have : (1 : ℝ) < exp 2 := one_lt_exp_iff.2 (by norm_num)
    simp only [sirOccupancy]
    norm_num
    linarith

/-- With `n(t, a) = e^{-a}` and `γ = 2`, `I = ∫_0^∞ e^{-3 a} da = 1/3` and `R = 1 - 1/3`. -/
example : compartmentSize (fun _ a => exp (-a)) (sirOccupancy 2) 7 .infective = 1 / 3 := by
  unfold compartmentSize
  have : ∀ a : ℝ, exp (-a) * sirOccupancy 2 a .infective = exp (-(3 * a)) := by
    intro a
    simp only [sirOccupancy]
    rw [← exp_add]
    ring_nf
  simp only [this, integral_exp_mul (by norm_num : (0 : ℝ) < 3)]

example : compartmentSize (fun _ a => exp (-a)) (sirOccupancy 2) 7 .removed = 2 / 3 := by
  unfold compartmentSize
  have : ∀ a : ℝ, exp (-a) * sirOccupancy 2 a .removed = exp (-a) - exp (-(3 * a)) := by
    intro a
    simp only [sirOccupancy]
    rw [mul_sub, mul_one, ← exp_add]
    ring_nf
  simp only [this]
  rw [integral_sub (integrableOn_exp_neg_Ioi 0) (integrableOn_exp_mul (by norm_num)),
    integral_exp_neg_Ioi_zero, integral_exp_mul (by norm_num)]
  norm_num

/-- A deterministic two-compartment life cycle `p(a, true) = 1` for `a < 1`, else `0`. -/
example : compartmentSize (fun _ a => exp (-a))
    (fun a i => occupancy (Measure.dirac ()) (fun a (_ : Unit) => decide (a < 1)) a i) 0 false =
      exp (-1) := by
  unfold compartmentSize
  have : ∀ a : ℝ, exp (-a) * occupancy (Measure.dirac ()) (fun a (_ : Unit) => decide (a < 1))
      a false = (Ici 1).indicator (fun a => exp (-a)) a := by
    intro a
    by_cases ha : a < 1
    · simp [occupancy, ha, not_le.2 ha]
    · simp [occupancy, ha, le_of_not_gt ha]
  simp only [this]
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.2 (Ici_subset_Ioi.2 one_pos),
    integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]

/-- The compartment sizes read the profile at their own time: along `nE (1/2)` at time `1`,
`I(1) = ∫_1^∞ (1/2) e^{-(a - 1)} e^{-a} da = e^{-1}/4`. -/
example : compartmentSize (nE (1 / 2)) (sirOccupancy 1) 1 .infective = exp (-1) / 4 := by
  unfold compartmentSize
  have h : ∀ a : ℝ, nE (1 / 2) 1 a * sirOccupancy 1 a .infective =
      (Ici 1).indicator (fun a => 1 / 2 * exp 1 * exp (-2 * a)) a := by
    intro a
    by_cases ha : 1 ≤ a
    · simp only [nE, ha, ↓reduceIte, sirOccupancy, indicator_of_mem (show a ∈ Ici (1 : ℝ) from ha)]
      rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
      ring_nf
    · simp [nE, ha]
  simp only [h]
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.2 (Ici_subset_Ioi.2 one_pos),
    integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by norm_num) 1]
  have he : exp (-1 : ℝ) = exp 1 * exp (-2 * 1) := by
    rw [← exp_add]
    norm_num
  rw [he]
  ring

/-- Conservation `S + I + R = 1` for `n(t, a) = e^{-a}` and `γ = 2`. -/
example : susceptible (fun _ a => exp (-a)) 7 +
    ∑ i, compartmentSize (fun _ a => exp (-a)) (sirOccupancy 2) 7 i = 1 :=
  susceptible_add_sum_compartmentSize (fun a _ => sum_sirOccupancy 2 a)
    (integrableOn_mul_sirOccupancy (n := fun _ a => exp (-a)) (t := 7) (γ := 2) (by norm_num)
      (integrableOn_exp_neg_Ioi 0))

/-! ### The SIR special case -/

/-- `τ(a) = 2 e^{-3 a}` gives the force of infection `2 I(t)`. -/
example (n : ℝ → ℝ → ℝ) (t : ℝ) :
    forceOfInfection (fun a => 2 * exp (-(3 * a))) n t =
      2 * compartmentSize n (sirOccupancy 3) t .infective :=
  forceOfInfection_eq (fun _ _ => rfl) n t

example : susceptible (nE (1 / 2)) 1 + compartmentSize (nE (1 / 2)) (sirOccupancy 1) 1 .infective +
    compartmentSize (nE (1 / 2)) (sirOccupancy 1) 1 .removed = 1 :=
  susceptible_add_infective_add_removed zero_le_one (integrableOn_nE _ _)

/-- Along `nE (1/2)` without transmission (`β = 0`, `γ = 1`), `S' = 0`, `I' = -I` and
`R' = I` on `[0, 2]`. -/
example : HasDerivWithinAt (susceptible (nE (1 / 2))) 0 (Icc 0 2) 1 := by
  have h := (isSolution_nE_zero 2 (1 / 2)).hasDerivWithinAt_susceptible (β := 0) zero_le_one
    (fun _ _ => by simp) (t := 1) ⟨zero_le_one, one_le_two⟩
  simpa using h

example : HasDerivWithinAt (fun s => compartmentSize (nE (1 / 2)) (sirOccupancy 1) s .infective)
    (-compartmentSize (nE (1 / 2)) (sirOccupancy 1) 1 .infective) (Icc 0 2) 1 := by
  have h := (isSolution_nE_zero 2 (1 / 2)).hasDerivWithinAt_infective (β := 0) zero_le_one
    (fun _ _ => by simp) (t := 1) ⟨zero_le_one, one_le_two⟩
  simpa using h

example : HasDerivWithinAt (fun s => compartmentSize (nE (1 / 2)) (sirOccupancy 1) s .removed)
    (compartmentSize (nE (1 / 2)) (sirOccupancy 1) 0 .infective) (Icc 0 2) 0 := by
  have h := (isSolution_nE_zero 2 (1 / 2)).hasDerivWithinAt_removed (β := 0) zero_le_one
    (fun _ _ => by simp) (t := 0) ⟨le_rfl, zero_le_two⟩
  simpa using h

/-- A solution on every `[0, T]`, shifted by `t₀ = 1`, solves the Kermack–McKendrick SIR system. -/
example : MathlibExt.Biology.Epidemiology.SIR.IsSolution 0 1 1
    (fun t => susceptible (nE (1 / 2)) (1 + t))
    (fun t => compartmentSize (nE (1 / 2)) (sirOccupancy 1) (1 + t) .infective)
    (fun t => compartmentSize (nE (1 / 2)) (sirOccupancy 1) (1 + t) .removed) :=
  isSolution_sir_comp_const_add (fun T => isSolution_nE_zero T (1 / 2)) zero_le_one
    (fun _ _ => by simp) one_pos

/-- With `x₀ = 1` the population is entirely infected: `S = 0` on `[0, 1]`. -/
example (t : ℝ) (ht : 0 ≤ t) (hT : t ≤ 1) : susceptible (nE 1) t = 0 := by
  have h0 : ∀ s : ℝ, 0 ≤ s → inflow (fun _ => 1) (nE 1) s = 0 := fun s hs => by
    simp [inflow, susceptible, integral_nE 1 hs]
  rw [(isSolution_nE_one 1).susceptible_eq ht hT,
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => h0 s (by
      rw [uIcc_of_le ht] at hs
      exact hs.1))]
  simp [susceptible, integral_nE 1 le_rfl]

example : IntervalIntegrable (inflow (fun _ => 1) (nE 1)) volume 0 1 :=
  (isSolution_nE_one 1).intervalIntegrable_inflow zero_le_one

end DomainsTest.Biology.Epidemiology.DecoratedAgeOfInfection
