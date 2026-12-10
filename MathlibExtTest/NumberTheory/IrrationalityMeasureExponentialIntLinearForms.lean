/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearForms
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pell-sequence tests for the exponential irrationality measure

The private declarations
`MathlibExtTest.NumberTheory.IrrationalityMeasureExponentialIntLinearForms.pell`,
`MathlibExtTest.NumberTheory.IrrationalityMeasureExponentialIntLinearForms.pell_nonneg`,
`MathlibExtTest.NumberTheory.IrrationalityMeasureExponentialIntLinearForms.pell_formula`,
`MathlibExtTest.NumberTheory.IrrationalityMeasureExponentialIntLinearForms.sqrt_bounds`,
`MathlibExtTest.NumberTheory.IrrationalityMeasureExponentialIntLinearForms.pell_error`, and
`MathlibExtTest.NumberTheory.IrrationalityMeasureExponentialIntLinearForms.pell_limits`
construct and verify integer approximations to the square root of two. The tests apply
the exponential linear-form theorem to these approximations, and to their negatives with
a modified finite prefix containing zero denominators.

Source: J. M. Borwein and P. B. Borwein, *Pi and the AGM: A Study in Analytic Number Theory
and Computational Complexity*, Wiley-Interscience, 1987, §11.3, Lemma 11.1.
-/

namespace MathlibExtTest.NumberTheory.IrrationalityMeasureExponentialIntLinearForms

open Filter
open scoped Topology
open MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearFormsWanted

private def pell : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((pell n).1 + 2 * (pell n).2, (pell n).1 + (pell n).2)

private lemma pell_nonneg (n : ℕ) : 0 ≤ (pell n).1 ∧ 0 ≤ (pell n).2 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    simp only [pell]
    constructor <;> omega

private lemma sqrt_bounds : 1 < Real.sqrt 2 ∧ (Real.sqrt 2) ^ 2 = 2 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact Real.sq_sqrt (by norm_num)

private lemma pell_formula (n : ℕ) :
    ((pell n).1 : ℝ) + ((pell n).2 : ℝ) * Real.sqrt 2 = (1 + Real.sqrt 2) ^ n ∧
    ((pell n).1 : ℝ) - ((pell n).2 : ℝ) * Real.sqrt 2 = (1 - Real.sqrt 2) ^ n := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    simp only [pell, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    constructor
    · rw [← ih.1]
      nlinarith [congrArg (fun x : ℝ => ((pell n).2 : ℝ) * x) sqrt_bounds.2]
    · rw [← ih.2]
      nlinarith [congrArg (fun x : ℝ => ((pell n).2 : ℝ) * x) sqrt_bounds.2]

private lemma pell_error (n : ℕ) :
    |((pell n).2 : ℝ) * Real.sqrt 2 - ((pell n).1 : ℝ)| = (Real.sqrt 2 - 1) ^ n := by
  rw [abs_sub_comm, (pell_formula n).2, abs_pow,
    abs_of_neg (show 1 - Real.sqrt 2 < 0 by linarith [sqrt_bounds.1])]
  congr 1
  ring

private lemma pell_limits :
    let σ := Real.log (1 + Real.sqrt 2)
    (∀ᶠ n in atTop, ((pell n).2 : ℝ) * Real.sqrt 2 - ((pell n).1 : ℝ) ≠ 0) ∧
    limsup (fun n : ℕ => if (pell n).2 = 0 then (⊥ : EReal)
      else (((Real.log |((pell n).2 : ℝ)| / (n : ℝ) : ℝ) : EReal))) atTop ≤ (σ : EReal) ∧
    Tendsto (fun n : ℕ => Real.log
      |((pell n).2 : ℝ) * Real.sqrt 2 - ((pell n).1 : ℝ)| / (n : ℝ))
      atTop (𝓝 (-σ)) := by
  intro σ
  have hlog : Real.log (Real.sqrt 2 - 1) = -σ := by
    have hi : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ := by
      rw [← one_div]
      apply (eq_div_iff (show 1 + Real.sqrt 2 ≠ 0 by positivity)).mpr
      nlinarith [sqrt_bounds.2]
    rw [hi, Real.log_inv]
  have hne : ∀ᶠ n in atTop,
      ((pell n).2 : ℝ) * Real.sqrt 2 - ((pell n).1 : ℝ) ≠ 0 := by
    apply Eventually.of_forall
    intro n
    exact abs_pos.mp (by rw [pell_error]; exact pow_pos (sub_pos.mpr sqrt_bounds.1) _)
  have hD : limsup (fun n : ℕ => if (pell n).2 = 0 then (⊥ : EReal)
      else (((Real.log |((pell n).2 : ℝ)| / (n : ℝ) : ℝ) : EReal))) atTop ≤ (σ : EReal) := by
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [eventually_gt_atTop 0] with n hn
    by_cases hq : (pell n).2 = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte, EReal.coe_le_coe_iff]
      have hqpos : (0 : ℝ) < |((pell n).2 : ℝ)| := abs_pos.mpr (by exact_mod_cast hq)
      have hqnonneg : (0 : ℝ) ≤ (pell n).2 := by exact_mod_cast (pell_nonneg n).2
      have hpnonneg : (0 : ℝ) ≤ (pell n).1 := by exact_mod_cast (pell_nonneg n).1
      have hbound : |((pell n).2 : ℝ)| ≤ (1 + Real.sqrt 2) ^ n := by
        rw [abs_of_nonneg hqnonneg, ← (pell_formula n).1]
        nlinarith [sqrt_bounds.1]
      have hh := Real.log_le_log hqpos hbound
      rw [Real.log_pow] at hh
      apply (div_le_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn)).mpr
      dsimp [σ]
      nlinarith
  have hE : Tendsto (fun n : ℕ => Real.log
      |((pell n).2 : ℝ) * Real.sqrt 2 - ((pell n).1 : ℝ)| / (n : ℝ))
      atTop (𝓝 (-σ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [pell_error, Real.log_pow, hlog]
    field_simp
  exact ⟨hne, hD, hE⟩

example : Irrational (Real.sqrt 2) ∧ Real.irrationalityExponent (Real.sqrt 2) ≤ 2 := by
  let σ := Real.log (1 + Real.sqrt 2)
  have hσ : 0 < σ := Real.log_pos (by linarith [sqrt_bounds.1])
  obtain ⟨hne, hD, hE⟩ := pell_limits
  have h := irrationalityMeasure_exponential_int_linear_forms (Real.sqrt 2)
    (fun n => (pell n).1) (fun n => (pell n).2) σ σ hσ hσ hne hD hE
  simpa only [div_self hσ.ne', show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_ofNat] using h

example :
    let q : ℕ → ℤ := fun n => if n < 2 then 0 else -(pell n).2
    q 1 = 0 ∧ q 2 < 0 ∧ Irrational (Real.sqrt 2) ∧
      Real.irrationalityExponent (Real.sqrt 2) ≤ 2 := by
  intro q
  let p : ℕ → ℤ := fun n => if n < 2 then 1 else -(pell n).1
  let σ := Real.log (1 + Real.sqrt 2)
  have hσ : 0 < σ := Real.log_pos (by linarith [sqrt_bounds.1])
  obtain ⟨hne, hD, hE⟩ := pell_limits
  have hne' : ∀ᶠ n in atTop, (q n : ℝ) * Real.sqrt 2 - (p n : ℝ) ≠ 0 := by
    filter_upwards [hne, eventually_ge_atTop 2] with n hn hn₂
    simpa only [p, q, ite_eq_right (not_lt.mpr hn₂), Int.cast_neg, neg_mul,
      neg_sub_neg, sub_ne_zero] using (sub_ne_zero.mp hn).symm
  have hD' : limsup (fun n : ℕ => if q n = 0 then (⊥ : EReal)
      else (((Real.log |(q n : ℝ)| / (n : ℝ) : ℝ) : EReal))) atTop ≤ (σ : EReal) := by
    have heq : (fun n : ℕ => if q n = 0 then (⊥ : EReal)
        else (((Real.log |(q n : ℝ)| / (n : ℝ) : ℝ) : EReal))) =ᶠ[atTop]
        (fun n : ℕ => if (pell n).2 = 0 then (⊥ : EReal)
        else (((Real.log |((pell n).2 : ℝ)| / (n : ℝ) : ℝ) : EReal))) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      simp only [q, ite_eq_right (not_lt.mpr hn), neg_eq_zero, Int.cast_neg, abs_neg]
    rwa [limsup_congr heq]
  have hE' : Tendsto (fun n : ℕ => Real.log |(q n : ℝ) * Real.sqrt 2 - (p n : ℝ)| /
      (n : ℝ)) atTop (𝓝 (-σ)) := by
    apply hE.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [p, q, ite_eq_right (not_lt.mpr hn), Int.cast_neg, neg_mul,
      neg_sub_neg, abs_sub_comm]
  have h := irrationalityMeasure_exponential_int_linear_forms (Real.sqrt 2) p q σ σ
    hσ hσ hne' hD' hE'
  refine ⟨by norm_num [q], by norm_num [q, pell], ?_⟩
  simpa only [div_self hσ.ne', show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_ofNat] using h

end MathlibExtTest.NumberTheory.IrrationalityMeasureExponentialIntLinearForms
