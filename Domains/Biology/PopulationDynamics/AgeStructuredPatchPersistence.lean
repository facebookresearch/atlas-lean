/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Survival of old cohorts in a single age-structured patch

The time-independent logistic model has no dispersal and unit regulation. The example has
fertility and mortality both equal to twice the initial density, an exponential of rate one.
Age is unbounded. In particular, this is not a counterexample to the finite-lifespan theorem.

Sources: V. Kozlov, S. Radosavljevic, V. G. Tkachev and U. Wennergren,
*Persistence analysis of the age-structured population model on several patches*,
arXiv:1608.04492v1, §§2–3, equations (1)–(7); the example is derived here.
For the finite-lifespan conditions see the same authors, *Global stability of an age-structured
population model on several temporally variable patches*, doi:10.1007/s00285-021-01701-3, §2.1.
-/

noncomputable section

namespace AgeStructuredPatch

open Real MeasureTheory Set Filter
open scoped Topology

/-- Linear survival from age `s` to age `a` is `exp (2 (exp (-a) - exp (-s)))`.
Hypotheses: mortality at age `v` is `2 exp (-v)`; the biological range is `0 ≤ s ≤ a`.
Sources: arXiv:1608.04492v1, §3, scalar net reproductive rate; evaluated here. -/
def survival (s a : ℝ) : ℝ := exp (2 * (exp (-a) - exp (-s)))

/-- The density at age `a` of a cohort of density `z` at age `s` is
`z S / (1 + z (1 - S))`, where `S` is linear survival from `s` to `a`.
Hypotheses: unit regulation, no dispersal, mortality `2 exp (-a)`; biologically `z ≥ 0`, `s ≤ a`.
Sources: arXiv:1608.04492v1, §2, equation (1); scalar characteristic derived here. -/
def cohort (z s a : ℝ) : ℝ := z * survival s a / (1 + z * (1 - survival s a))

private lemma survival_le_one {s a : ℝ} (h : s ≤ a) : survival s a ≤ 1 := by
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg h))))

private lemma den_pos {z s a : ℝ} (hz : 0 ≤ z) (h : s ≤ a) :
    0 < 1 + z * (1 - survival s a) := by
  linarith [mul_nonneg hz (sub_nonneg.mpr (survival_le_one h))]

private lemma cohort_bounds {z s a : ℝ} (hz : 0 ≤ z) (h : s ≤ a) :
    0 ≤ cohort z s a ∧ cohort z s a ≤ z := by
  have hS := survival_le_one h
  have hpos : 0 < survival s a := exp_pos _
  have hd := den_pos hz h
  unfold cohort
  refine ⟨by positivity, (div_le_iff₀ hd).mpr ?_⟩
  calc z * survival s a ≤ z * 1 := mul_le_mul_of_nonneg_left hS hz
       _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hz (sub_nonneg.mpr hS)]) hz

private lemma survival_deriv (s a : ℝ) : HasDerivAt (survival s)
    (-(2 * exp (-a)) * survival s a) a := by
  unfold survival
  convert (((((hasDerivAt_id a).neg.exp).sub_const (exp (-s))).const_mul 2).exp) using 1 <;>
    dsimp <;> ring

/-- The explicit cohort starts at density `z` and its age derivative is
`-2 exp (-a) n (1 + n)` for its current density `n`.
Hypotheses: `z ≥ 0`.
Hypotheses: `s ≤ a` for the initial and terminal ages.
Sources: arXiv:1608.04492v1, §2, equation (1), one patch; verification derived here. -/
theorem cohort_characteristic {z s a : ℝ} (hz : 0 ≤ z) (h : s ≤ a) :
    cohort z s s = z ∧ HasDerivAt (cohort z s)
      (-(2 * exp (-a)) * cohort z s a * (1 + cohort z s a)) a := by
  refine ⟨by simp [cohort, survival], ?_⟩
  have hs := survival_deriv s a
  have hd := (den_pos hz h).ne'
  unfold cohort
  convert (hs.const_mul z).div ((((hs.const_sub 1).const_mul z).const_add 1)) hd using 1 <;>
    field_simp <;> ring

/-- The explicit survival is the exponential of the negative accumulated mortality.
Hypotheses: the integration limits `s` and `a` are real; the integral is oriented.
Sources: arXiv:1608.04492v1, §3, scalar net reproductive rate; evaluated here. -/
theorem survival_eq_integral (s a : ℝ) :
    survival s a = exp (-(∫ v in s..a, 2 * exp (-v))) := by
  have hi : (∫ v in s..a, 2 * exp (-v)) = -2 * exp (-a) - -2 * exp (-s) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => -2 * exp (-v))
    · intro x _
      convert ((hasDerivAt_id x).neg.exp.const_mul (-2)) using 1 <;> dsimp <;> ring
    · exact (show Continuous (fun v : ℝ => 2 * exp (-v)) by fun_prop).intervalIntegrable _ _
  rw [hi]; unfold survival; congr 1; ring

/-- The birth integral against the initial density equals its value one at age zero.
Hypotheses: fertility `2 exp (-a)`, initial density `exp (-a)`, and all positive ages.
Sources: arXiv:1608.04492v1, §2, equations (2)–(3); compatibility evaluated here. -/
theorem initial_birth_integral : (∫ a : ℝ in Ioi 0, 2 * exp (-a) * exp (-a)) = 1 := by
  have he (a : ℝ) : 2 * exp (-a) * exp (-a) = 2 * exp ((-2) * a) := by
    rw [mul_assoc, ← exp_add]; congr 2 <;> ring
  simp_rw [he]; rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
  norm_num

private lemma survival_limit : Tendsto (survival 0) atTop (𝓝 (exp (-2))) := by
  have ht : Tendsto (fun a : ℝ => exp (-a)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa [survival] using (Real.continuous_exp.tendsto _).comp ((ht.sub_const (exp (-0))).const_mul 2)

private lemma reproductive_integral :
    (∫ a : ℝ in Ioi 0, 2 * exp (-a) * survival 0 a) = 1 - exp (-2) := by
  have hd (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) : HasDerivAt (fun a => -survival 0 a)
      (2 * exp (-x) * survival 0 x) x := by
    convert (survival_deriv 0 x).neg using 1 <;> ring
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun x _ => mul_nonneg (by positivity) (exp_pos _).le) survival_limit.neg
  simpa [survival] using hi

/-- The scalar net reproductive rate, defined using accumulated mortality, is `1 - exp (-2) < 1`.
Hypotheses: one patch, fertility and mortality `2 exp (-a)`, with no terminal age.
Sources: arXiv:1608.04492v1, §3, scalar net reproductive rate; evaluation derived here. -/
theorem reproduction_number :
    (∫ a : ℝ in Ioi 0, 2 * exp (-a) * exp (-(∫ v in (0 : ℝ)..a, 2 * exp (-v)))) =
      1 - exp (-2) ∧ 1 - exp (-2) < 1 := by
  simp_rw [← survival_eq_integral]
  exact ⟨reproductive_integral, by linarith [exp_pos (-2)]⟩

private lemma old_lower {s a : ℝ} (hs : 0 ≤ s) (ha : s ≤ a) :
    exp (-s) * (exp (-2) / 2) ≤ cohort (exp (-s)) s a := by
  have hz := (exp_pos (-s)).le
  have hz1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hS := survival_le_one ha
  have hS0 : 0 < survival s a := exp_pos _
  have hSe : exp (-2) ≤ survival s a := exp_le_exp.mpr (by linarith [exp_pos (-a)])
  have hd := den_pos hz ha
  have hD : 1 + exp (-s) * (1 - survival s a) ≤ 2 := by
    nlinarith [mul_nonneg hz hS0.le]
  apply (le_div_iff₀ hd).mpr
  calc exp (-s) * (exp (-2) / 2) * (1 + exp (-s) * (1 - survival s a)) ≤
        exp (-s) * (exp (-2) / 2) * 2 := mul_le_mul_of_nonneg_left hD (by positivity)
       _ = exp (-s) * exp (-2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hSe hz

/-- Integrating the individuals present initially over their initial ages leaves a time-uniform
positive lower bound on their surviving mass, without counting any later births.
Hypotheses: elapsed time `t ≥ 0` and initial density `exp (-s)` at starting age `s ≥ 0`.
Sources: arXiv:1608.04492v1, §§2–3, equation (1); infinite-lifespan estimate derived here. -/
theorem surviving_initial_mass {t : ℝ} (ht : 0 ≤ t) :
    0 < exp (-2) / 2 ∧ exp (-2) / 2 ≤ ∫ s : ℝ in Ioi 0, cohort (exp (-s)) s (s + t) := by
  have hmeas : Measurable (fun s : ℝ => cohort (exp (-s)) s (s + t)) := by
    unfold cohort survival; fun_prop
  have hint : IntegrableOn (fun s : ℝ => cohort (exp (-s)) s (s + t)) (Ioi 0) := by
    apply (integrableOn_exp_neg_Ioi 0).mono' hmeas.aestronglyMeasurable
    filter_upwards with s
    have h := cohort_bounds (exp_pos (-s)).le (show s ≤ s + t by linarith)
    simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  refine ⟨by positivity, ?_⟩
  calc exp (-2) / 2 = ∫ s : ℝ in Ioi 0, exp (-s) * (exp (-2) / 2) := by
         rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
       _ ≤ _ := setIntegral_mono_on ((integrableOn_exp_neg_Ioi 0).mul_const _) hint
         measurableSet_Ioi fun s hs => old_lower (le_of_lt hs) (by linarith)

end AgeStructuredPatch
