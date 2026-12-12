/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Log-linear model of intervention effects on the reproduction number

For countries `c`, days `t` and interventions `i`, with indicators `x_{i,t,c} ∈ {0, 1}` of the
active interventions, the reproduction number is

`R_{t,c} = R_{0,c} ∏ᵢ exp (-α_{i,c} x_{i,t,c})`, `α_{i,c} = αᵢ + z_{i,c}`,

where `R_{0,c} > 0` is the country's baseline, `αᵢ` the mean effect of intervention `i` and
`z_{i,c}` the country's deviation from it, drawn from `N(0, σᵢ²)` (partial pooling). The
*effectiveness* of an intervention with effect `α` is `e = 1 - exp (-α)`, the fraction of the
reproduction number it removes.

Here `reproductionNumber R₀ α x` is the reproduction number of one country on one day, with
baseline `R₀`, the country's effects `α` and the indicators `x` (`true` for an active
intervention); `countryReproductionNumber` assembles `R_{t,c}` from the mean effects and the
country deviations.

Source: J. M. Brauner, S. Mindermann, M. Sharma et al., *Inferring the effectiveness of
government interventions against COVID-19*, Science 371 (2021) eabd9338, Materials and methods,
"Model". The growth rate uses the Euler–Lotka relation `R = (1 + r / b)^a` for a gamma
generation interval of shape `a` and rate `b`
(`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_gammaMeasure`).

## Main definitions

* `reproductionNumber`, `countryReproductionNumber`: the model's reproduction number.
* `effectiveness`, `jointEffectiveness`: the effectiveness of one intervention and of a set.
* `growthRate a b R = b (R^{1/a} - 1)`: the growth rate for a gamma generation interval.

## Main results

* `log_reproductionNumber`: `log R` is linear in the indicators;
  `reproductionNumber_update_true`: switching on intervention `i` multiplies `R` by `1 - eᵢ`,
  whatever `R₀` and the other interventions are, so it removes `eᵢ R`
  (`reproductionNumber_sub_update_true`).
* `jointEffectiveness_eq`: `e_A = 1 - exp (-∑_{i ∈ A} αᵢ)`; for nonnegative effects,
  `effectiveness_le_jointEffectiveness` and `jointEffectiveness_le_sum` give
  `max_{i ∈ A} eᵢ ≤ e_A ≤ ∑_{i ∈ A} eᵢ`.
* `reproductionNumber_lt_one_iff`: with the set `A` active, `R < 1` iff
  `∑_{i ∈ A} αᵢ > log R₀`.
* `effectiveness_isMedian_gaussianReal`, `integral_effectiveness_gaussianReal`,
  `integral_effectiveness_gaussianReal_lt`: for an effect `α + z`, `z ∼ N(0, σ²)`, the median
  effectiveness is `1 - exp (-α)` and the mean is `1 - exp (-α + σ² / 2)`, smaller when `σ² > 0`.
* `growthRate_spec`, `eq_growthRate`: `growthRate a b R` is the unique growth rate `r > -b`
  with Euler–Lotka reproduction number `R` for the gamma generation interval;
  `one_add_growthRate_div_update_true`: switching on intervention `i` multiplies `1 + r / b`
  by `exp (-αᵢ / a)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal ENNReal

namespace Domains.Biology.Epidemiology.LogLinearInterventionEffects

variable {ι : Type*}

/-- The **reproduction number of the log-linear model** for one country on one day:
`R₀ ∏ᵢ exp (-αᵢ xᵢ)`, with baseline `R₀`, effects `αᵢ` and indicators `xᵢ ∈ {0, 1}` of the active
interventions (`x i = true` when intervention `i` is active). -/
noncomputable def reproductionNumber [Fintype ι] (R₀ : ℝ) (α : ι → ℝ) (x : ι → Bool) : ℝ :=
  R₀ * ∏ i, exp (-α i * (if x i then 1 else 0))

/-- The model's **reproduction number `R_{t,c}`** for the country `c` on the day `t`: baseline
`R₀ c`, effects `αᵢ + zᵢ_c` (mean effect plus the country's deviation) and indicators
`x i t c`. In the source the deviations `zᵢ_c` are independent draws from `N(0, σᵢ²)`. -/
noncomputable def countryReproductionNumber [Fintype ι] {C T : Type*} (R₀ : C → ℝ) (α : ι → ℝ)
    (z : ι → C → ℝ) (x : ι → T → C → Bool) (t : T) (c : C) : ℝ :=
  reproductionNumber (R₀ c) (fun i => α i + z i c) (fun i => x i t c)

/-- The **effectiveness** `1 - exp (-α)` of an intervention with effect `α`: the fraction of the
reproduction number that switching it on removes. -/
noncomputable def effectiveness (α : ℝ) : ℝ :=
  1 - exp (-α)

/-- The **joint effectiveness** `1 - ∏_{i ∈ A} (1 - eᵢ)` of a set `A` of interventions with
effects `αᵢ`. -/
noncomputable def jointEffectiveness (α : ι → ℝ) (A : Finset ι) : ℝ :=
  1 - ∏ i ∈ A, (1 - effectiveness (α i))

/-- The **growth rate** `b (R^{1/a} - 1)` of an epidemic with reproduction number `R` and a gamma
generation interval of shape `a` and rate `b` (see `growthRate_spec`). -/
noncomputable def growthRate (a b R : ℝ) : ℝ :=
  b * (R ^ (1 / a) - 1)

theorem one_sub_effectiveness (α : ℝ) : 1 - effectiveness α = exp (-α) := by
  simp [effectiveness]

theorem reproductionNumber_eq [Fintype ι] (R₀ : ℝ) (α : ι → ℝ) (x : ι → Bool) :
    reproductionNumber R₀ α x = R₀ * exp (-∑ i, α i * (if x i then 1 else 0)) := by
  simp only [reproductionNumber, ← Real.exp_sum, neg_mul, Finset.sum_neg_distrib]

theorem reproductionNumber_pos [Fintype ι] {R₀ : ℝ} (hR₀ : 0 < R₀) (α : ι → ℝ) (x : ι → Bool) :
    0 < reproductionNumber R₀ α x := by
  rw [reproductionNumber_eq]
  positivity

/-- **(1) Log-linearity.** `log R = log R₀ - ∑ᵢ αᵢ xᵢ`. -/
theorem log_reproductionNumber [Fintype ι] {R₀ : ℝ} (hR₀ : 0 < R₀) (α : ι → ℝ) (x : ι → Bool) :
    log (reproductionNumber R₀ α x) = log R₀ - ∑ i, α i * (if x i then 1 else 0) := by
  rw [reproductionNumber_eq, log_mul hR₀.ne' (exp_pos _).ne', log_exp]
  ring

/-- **(1) Switching on one intervention.** If intervention `i` is off, switching it on multiplies
the reproduction number by `1 - eᵢ`, whatever the baseline and the other interventions. -/
theorem reproductionNumber_update_true [Fintype ι] [DecidableEq ι] (R₀ : ℝ) (α : ι → ℝ)
    {x : ι → Bool} {i : ι} (hi : x i = false) :
    reproductionNumber R₀ α (Function.update x i true) =
      (1 - effectiveness (α i)) * reproductionNumber R₀ α x := by
  have hfun : (fun j => α j * (if Function.update x i true j then (1 : ℝ) else 0)) =
      Function.update (fun j => α j * (if x j then (1 : ℝ) else 0)) i (α i) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [Function.update_of_ne h]
  have hsum : ∑ j, α j * (if Function.update x i true j then (1 : ℝ) else 0) =
      α i + ∑ j, α j * (if x j then (1 : ℝ) else 0) := by
    rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase Finset.univ (fun j => α j * (if x j then (1 : ℝ) else 0))
        (Finset.mem_univ i)]
    simp [hi]
  rw [reproductionNumber_eq, reproductionNumber_eq, hsum, one_sub_effectiveness, neg_add,
    exp_add]
  ring

/-- **(1) Absolute reduction.** Switching on intervention `i` removes `eᵢ R` from the reproduction
number `R`. -/
theorem reproductionNumber_sub_update_true [Fintype ι] [DecidableEq ι] (R₀ : ℝ) (α : ι → ℝ)
    {x : ι → Bool} {i : ι} (hi : x i = false) :
    reproductionNumber R₀ α x - reproductionNumber R₀ α (Function.update x i true) =
      effectiveness (α i) * reproductionNumber R₀ α x := by
  rw [reproductionNumber_update_true R₀ α hi]
  ring

/-- **(2) Combination.** `e_A = 1 - exp (-∑_{i ∈ A} αᵢ)`. -/
theorem jointEffectiveness_eq (α : ι → ℝ) (A : Finset ι) :
    jointEffectiveness α A = 1 - exp (-∑ i ∈ A, α i) := by
  simp only [jointEffectiveness, one_sub_effectiveness, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- **(2) Lower bound.** With nonnegative effects, each intervention of `A` is at most as
effective as `A`: `max_{i ∈ A} eᵢ ≤ e_A`. -/
theorem effectiveness_le_jointEffectiveness {α : ι → ℝ} {A : Finset ι}
    (hα : ∀ j ∈ A, 0 ≤ α j) {i : ι} (hi : i ∈ A) :
    effectiveness (α i) ≤ jointEffectiveness α A := by
  rw [jointEffectiveness_eq, effectiveness]
  have := Finset.single_le_sum hα hi
  linarith [exp_le_exp.mpr (neg_le_neg this)]

/-- **(2) Union bound.** With nonnegative effects, `e_A ≤ ∑_{i ∈ A} eᵢ`. -/
theorem jointEffectiveness_le_sum {α : ι → ℝ} {A : Finset ι} (hα : ∀ j ∈ A, 0 ≤ α j) :
    jointEffectiveness α A ≤ ∑ i ∈ A, effectiveness (α i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [jointEffectiveness]
  | insert j A hj ih =>
    have ih' := ih fun k hk => hα k (Finset.mem_insert_of_mem hk)
    rw [jointEffectiveness] at ih' ⊢
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hP : ∏ k ∈ A, (1 - effectiveness (α k)) = exp (-∑ k ∈ A, α k) := by
      simp only [one_sub_effectiveness, ← Real.exp_sum, Finset.sum_neg_distrib]
    have hP0 : 0 ≤ ∏ k ∈ A, (1 - effectiveness (α k)) := by
      rw [hP]
      positivity
    have hP1 : ∏ k ∈ A, (1 - effectiveness (α k)) ≤ 1 := by
      rw [hP, exp_le_one_iff, neg_nonpos]
      exact Finset.sum_nonneg fun k hk => hα k (Finset.mem_insert_of_mem hk)
    have hej : 0 ≤ effectiveness (α j) := by
      rw [effectiveness, sub_nonneg, exp_le_one_iff, neg_nonpos]
      exact hα j (Finset.mem_insert_self j A)
    nlinarith [mul_nonneg hej (sub_nonneg.mpr hP1)]

/-- **(3) Control threshold.** With exactly the interventions of `A` active, the reproduction
number is below `1` iff `∑_{i ∈ A} αᵢ > log R₀`. -/
theorem reproductionNumber_lt_one_iff [Fintype ι] [DecidableEq ι] {R₀ : ℝ} (hR₀ : 0 < R₀)
    (α : ι → ℝ) (A : Finset ι) :
    reproductionNumber R₀ α (fun i => decide (i ∈ A)) < 1 ↔ log R₀ < ∑ i ∈ A, α i := by
  have hsum : ∑ i, α i * (if decide (i ∈ A) = true then (1 : ℝ) else 0) = ∑ i ∈ A, α i := by
    simp only [decide_eq_true_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [reproductionNumber_eq, hsum, ← log_lt_log_iff (by positivity) one_pos,
    log_mul hR₀.ne' (exp_pos _).ne', log_exp, log_one]
  constructor <;> intro h <;> linarith

theorem effectiveness_le_effectiveness_iff {α β : ℝ} :
    effectiveness α ≤ effectiveness β ↔ α ≤ β := by
  rw [effectiveness, effectiveness, sub_le_sub_iff_left, exp_le_exp, neg_le_neg_iff]

/-- **(4) Median effectiveness.** If the effect is `α + z` with `z ∼ N(0, v)`, then `1 - exp (-α)`
is a median of the effectiveness: it is at least and at most that value with probability at
least `1 / 2` each. -/
theorem effectiveness_isMedian_gaussianReal (α : ℝ) (v : ℝ≥0) :
    1 / 2 ≤ gaussianReal 0 v {z | effectiveness (α + z) ≤ effectiveness α} ∧
      1 / 2 ≤ gaussianReal 0 v {z | effectiveness α ≤ effectiveness (α + z)} := by
  have hle : {z : ℝ | effectiveness (α + z) ≤ effectiveness α} = Set.Iic 0 := by
    ext z
    simp [effectiveness_le_effectiveness_iff]
  have hge : {z : ℝ | effectiveness α ≤ effectiveness (α + z)} = Set.Ici 0 := by
    ext z
    simp [effectiveness_le_effectiveness_iff]
  have hsymm : gaussianReal 0 v (Set.Ici 0) = gaussianReal 0 v (Set.Iic 0) := by
    have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Ici]
    congr 1
    ext z
    simp
  have htot : gaussianReal 0 v (Set.Iic 0) + gaussianReal 0 v (Set.Ioi 0) = 1 := by
    rw [← measure_union (Set.disjoint_left.mpr fun _ h₁ h₂ => not_lt.mpr h₁ h₂) measurableSet_Ioi,
      Set.Iic_union_Ioi, measure_univ]
  have hmono : gaussianReal 0 v (Set.Ioi 0) ≤ gaussianReal 0 v (Set.Ici 0) :=
    measure_mono Set.Ioi_subset_Ici_self
  have half : 1 / 2 ≤ gaussianReal 0 v (Set.Iic 0) := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]
    calc (1 : ℝ≥0∞) = gaussianReal 0 v (Set.Iic 0) + gaussianReal 0 v (Set.Ioi 0) := htot.symm
      _ ≤ gaussianReal 0 v (Set.Iic 0) + gaussianReal 0 v (Set.Iic 0) :=
        add_le_add le_rfl (hmono.trans hsymm.le)
  rw [hle, hge, hsymm]
  exact ⟨half, half⟩

/-- **(4) Mean effectiveness.** If the effect is `α + z` with `z ∼ N(0, v)`, the mean
effectiveness is `1 - exp (-α + v / 2)`. -/
theorem integral_effectiveness_gaussianReal (α : ℝ) (v : ℝ≥0) :
    ∫ z, effectiveness (α + z) ∂(gaussianReal 0 v) = 1 - exp (-α + v / 2) := by
  have hmgf : ∫ z, exp (-1 * z) ∂(gaussianReal 0 v) = exp (v / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (-1)
    simp only [mgf, id] at h
    rw [h]
    congr 1
    ring
  have hint : Integrable (fun z => exp (-α) * exp (-1 * z)) (gaussianReal 0 v) :=
    (integrable_exp_mul_gaussianReal (-1)).const_mul _
  have hfun : (fun z => effectiveness (α + z)) = fun z => 1 - exp (-α) * exp (-1 * z) := by
    funext z
    rw [effectiveness, ← exp_add]
    ring_nf
  rw [hfun, integral_sub (integrable_const 1) hint, integral_const, integral_const_mul, hmgf,
    ← exp_add]
  simp

/-- **(4) The mean is below the median.** For `v > 0` the mean effectiveness is smaller than the
median `1 - exp (-α)`. -/
theorem integral_effectiveness_gaussianReal_lt (α : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ∫ z, effectiveness (α + z) ∂(gaussianReal 0 v) < effectiveness α := by
  rw [integral_effectiveness_gaussianReal, effectiveness]
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  linarith [exp_lt_exp.mpr (show -α < -α + (v : ℝ) / 2 by linarith)]

/-- **(5) Growth rate.** For a gamma generation interval of shape `a > 0` and rate `b > 0` and a
reproduction number `R > 0`, the growth rate `r = b (R^{1/a} - 1)` exceeds `-b` and solves the
Euler–Lotka equation with reproduction number `R`. -/
theorem growthRate_spec {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    -b < growthRate a b R ∧
      MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber (gammaMeasure a b)
        (growthRate a b R) = R := by
  have hroot : 0 < R ^ (1 / a) := rpow_pos_of_pos hR _
  have hgt : -b < growthRate a b R := by
    rw [growthRate]
    nlinarith
  refine ⟨hgt, ?_⟩
  rw [MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_gammaMeasure ha hb hgt]
  have h1 : 1 + growthRate a b R / b = R ^ (1 / a) := by
    rw [growthRate]
    field_simp
    ring
  rw [h1, ← rpow_mul hR.le, one_div_mul_cancel ha.ne', rpow_one]

/-- **(5) Uniqueness of the growth rate.** A growth rate `r > -b` whose Euler–Lotka reproduction
number for the gamma generation interval is `R` equals `b (R^{1/a} - 1)`. -/
theorem eq_growthRate {a b R r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : -b < r)
    (h : MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber (gammaMeasure a b) r = R) :
    r = growthRate a b R := by
  rw [MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_gammaMeasure ha hb hr] at h
  have hpos : 0 < 1 + r / b := by
    have : -1 < r / b := by rwa [lt_div_iff₀ hb, neg_one_mul]
    linarith
  have hroot : 1 + r / b = R ^ (1 / a) := by
    rw [← h, ← rpow_mul hpos.le, mul_one_div_cancel ha.ne', rpow_one]
  rw [growthRate, ← hroot]
  field_simp
  ring

/-- **(5) Effect of one intervention on the growth rate.** Switching on intervention `i`
multiplies `1 + r / b` by `exp (-αᵢ / a)`, where `r` is the growth rate of the reproduction
number for a gamma generation interval of shape `a` and rate `b`. -/
theorem one_add_growthRate_div_update_true [Fintype ι] [DecidableEq ι] {a b R₀ : ℝ} (hb : 0 < b)
    (hR₀ : 0 < R₀) (α : ι → ℝ) {x : ι → Bool} {i : ι} (hi : x i = false) :
    1 + growthRate a b (reproductionNumber R₀ α (Function.update x i true)) / b =
      exp (-α i / a) * (1 + growthRate a b (reproductionNumber R₀ α x) / b) := by
  rw [reproductionNumber_update_true R₀ α hi, one_sub_effectiveness]
  have hR := reproductionNumber_pos hR₀ α x
  simp only [growthRate]
  field_simp
  rw [mul_rpow (exp_pos _).le hR.le, ← exp_mul]
  ring_nf

end Domains.Biology.Epidemiology.LogLinearInterventionEffects
