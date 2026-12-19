/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DrugSanctuaryBranchingComplete
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for `Domains.Biology.CancerGenomics.DrugSanctuaryBranchingComplete`

Positive nonzero tests for both `isBackwardSolution_generatingFunction` and `populationGF_eq_prod`,
plus a genuinely checked negative boundary test showing that dropping `x ∈ Icc 0 1` (using
`x ≡ 2` with a valid pure-birth parameter set) causes `IsBackwardSolution` to fail by finite-time
blow-up before `t = 1`.
-/

namespace DrugSanctuaryBranchingCompleteTest

open Set
open Domains.Biology.CancerGenomics.DrugSanctuaryBranching
open WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted

/-- Concrete valid parameters with nonzero birth, death, migration, and mutation rates. -/
private noncomputable def sampleParams : Params where
  β := fun _ => 1
  α := fun _ => 1 / 2
  D := fun j => if j = 0 then 0 else 1
  ic50 := 1
  ρ := 2
  m := 1
  s := 1 / 4
  v := 1 / 3
  u := 1 / 5

private lemma sampleParams_isValid : sampleParams.IsValid where
  β_nonneg := fun _ => by norm_num [sampleParams]
  α_nonneg := fun _ => by norm_num [sampleParams]
  D_nonneg := fun j => by fin_cases j <;> norm_num [sampleParams]
  D_lt := by norm_num [sampleParams]
  ic50_pos := by norm_num [sampleParams]
  one_lt_ρ := by norm_num [sampleParams]
  m_pos := by norm_num [sampleParams]
  s_nonneg := by norm_num [sampleParams]
  s_lt_one := by norm_num [sampleParams]
  v_nonneg := by norm_num [sampleParams]
  u_nonneg := by norm_num [sampleParams]
  u_le_one := by norm_num [sampleParams]

private lemma half_mem_Icc : (fun _ : CellType => (1 / 2 : ℝ)) ∈ Icc 0 1 :=
  ⟨fun _ => by norm_num, fun _ => by norm_num⟩

/-- Positive nonzero test for `isBackwardSolution_generatingFunction`: at `x ≡ 1/2`, the
generating functions solve the backward equations on `[0, ∞)`, with nonzero initial value
`F_{(0, 0)}(1/2; 0) = 1/2`. -/
example :
    let x : CellType → ℝ := fun _ => 1 / 2
    IsBackwardSolution sampleParams x
      (fun t k => generatingFunction sampleParams sampleParams_isValid x k t) ∧
    generatingFunction sampleParams sampleParams_isValid x (0, 0) 0 = 1 / 2 := by
  refine ⟨isBackwardSolution_generatingFunction sampleParams sampleParams_isValid _ half_mem_Icc,
    ?_⟩
  rw [generatingFunction_zero]

/-- Positive nonzero test for `populationGF_eq_prod`: at `x ≡ 1/2`, multi-type initial counts
`n₀ = 2 δ_{(0, 0)} + δ_{(1, 1)}`, and `t = 1` (and `t = 0`), the population generating function
factors into the product of single-cell generating functions and evaluates to `1/8 ≠ 0` at `0`. -/
example :
    let x : CellType → ℝ := fun _ => 1 / 2
    let n₀ : CellType → ℕ := fun k => if k = (0, 0) then 2 else if k = (1, 1) then 1 else 0
    populationGF sampleParams sampleParams_isValid x n₀ 1 =
      ∏ k, generatingFunction sampleParams sampleParams_isValid x k 1 ^ n₀ k ∧
    populationGF sampleParams sampleParams_isValid x n₀ 0 = 1 / 8 := by
  refine ⟨populationGF_eq_prod sampleParams sampleParams_isValid _ half_mem_Icc _ zero_le_one, ?_⟩
  rw [populationGF_eq_prod sampleParams sampleParams_isValid _ half_mem_Icc _ le_rfl]
  simp only [generatingFunction_zero]
  norm_num [Fintype.prod_prod_type, Fin.prod_univ_two]

/-- Valid pure-birth parameters (`b_{(0, 0)} = 1`, `d = 0`, `v = 0`, `u = 0`) for the negative
boundary test. -/
private def yuleParams : Params where
  β := fun _ => 1
  α := fun _ => 0
  D := fun j => if j = 0 then 0 else 1
  ic50 := 1
  ρ := 2
  m := 1
  s := 0
  v := 0
  u := 0

private lemma yuleParams_isValid : yuleParams.IsValid where
  β_nonneg := fun _ => by norm_num [yuleParams]
  α_nonneg := fun _ => by norm_num [yuleParams]
  D_nonneg := fun j => by fin_cases j <;> norm_num [yuleParams]
  D_lt := by norm_num [yuleParams]
  ic50_pos := by norm_num [yuleParams]
  one_lt_ρ := by norm_num [yuleParams]
  m_pos := by norm_num [yuleParams]
  s_nonneg := by norm_num [yuleParams]
  s_lt_one := by norm_num [yuleParams]
  v_nonneg := by norm_num [yuleParams]
  u_nonneg := by norm_num [yuleParams]
  u_le_one := by norm_num [yuleParams]

/-- Genuinely checked negative boundary test: when `x ∈ Icc 0 1` is dropped and replaced by
`x ≡ 2` (with all other hypotheses `yuleParams.IsValid` holding), the backward ODE for component
`(0, 0)` is `F' = F² - F` with `F(0) = 2`, which blows up at `t = log 2 < 1`; hence
`isBackwardSolution_generatingFunction` fails. -/
example :
    ¬ IsBackwardSolution yuleParams (fun _ => 2)
        (fun t k => generatingFunction yuleParams yuleParams_isValid (fun _ => 2) k t) := by
  intro hsol
  set F : ℝ → CellType → ℝ :=
    fun t k => generatingFunction yuleParams yuleParams_isValid (fun _ => 2) k t
  set f : ℝ → ℝ := fun t => F t (0, 0)
  have hf0 : f 0 = 2 := congrFun hsol.1 (0, 0)
  have hf_cont : ContinuousOn f (Ici 0) := (continuous_apply (0, 0)).comp_continuousOn hsol.2.1
  have hb00 : birthRate yuleParams (0, 0) = 1 := by
    simp [birthRate, yuleParams]
  have hf_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (f t ^ 2 - f t) (Ici t) t := by
    intro t ht
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CellType => ℝ) (0, 0)).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hsol.2.2 t ht)
    have hbf : backwardField yuleParams (F t) (0, 0) = f t ^ 2 - f t := by
      rw [(backwardField_apply yuleParams (F t)).1, hb00]
      simp [deathRate, yuleParams, f]
    rw [← hbf]
    exact h1
  have hexp_neg_deriv : ∀ t : ℝ,
      HasDerivWithinAt (fun s => Real.exp (-s)) (-Real.exp (-t)) (Ici t) t := by
    intro t
    have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt (s := Ici t)
    convert h1 using 1
    · funext s; rfl
    · ring
  -- `k t = (f t - 1) * exp (-t)` has nonnegative right derivative `(f t - 1)^2 * exp (-t)`,
  -- so `k t ≥ k 0 = 1`, whence `f t > 1 > 0` for all `t ≥ 0`.
  let k : ℝ → ℝ := fun t => (f t - 1) * Real.exp (-t)
  have hk_cont : ContinuousOn k (Ici 0) :=
    (hf_cont.sub continuousOn_const).mul (Real.continuous_exp.comp continuous_neg).continuousOn
  have hk_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt k ((f t - 1) ^ 2 * Real.exp (-t)) (Ici t) t := by
    intro t ht
    have h1 := (hf_deriv t ht).sub_const 1
    convert h1.mul (hexp_neg_deriv t) using 1
    ring
  have hf_pos : ∀ t ∈ Ici (0 : ℝ), 0 < f t := by
    intro t ht
    have hcont' : ContinuousOn (fun s => (f s - 1) ^ 2 * Real.exp (-s)) (Icc 0 t) :=
      (((hf_cont.mono Icc_subset_Ici_self).sub continuousOn_const).pow 2).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hk_cont.mono Icc_subset_Ici_self)
      (fun s hs => (hk_deriv s hs.1.le).mono Ioi_subset_Ici_self)
      (hcont'.intervalIntegrable_of_Icc ht)
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (f s - 1) ^ 2 * Real.exp (-s) :=
      intervalIntegral.integral_nonneg ht fun s _ => by positivity
    have hkt : k 0 ≤ k t := by linarith
    simp only [k, hf0, neg_zero, Real.exp_zero, mul_one] at hkt
    have he : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have h1 : 1 ≤ (f t - 1) * Real.exp (-t) := by linarith
    have h2 : 0 < f t - 1 := by
      by_contra hle
      push Not at hle
      have : (f t - 1) * Real.exp (-t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle he.le
      linarith
    linarith
  -- Now `q t = (1 - 1 / f t) * exp (-t)` has zero right derivative on `[0, 1]`, so `q 1 = q 0`.
  let q : ℝ → ℝ := fun t => (1 - 1 / f t) * Real.exp (-t)
  have hq_cont : ContinuousOn q (Ici 0) :=
    (continuousOn_const.sub (continuousOn_const.div hf_cont fun t ht => (hf_pos t ht).ne')).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hq_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q 0 (Ici t) t := by
    intro t ht
    have hft0 : f t ≠ 0 := (hf_pos t ht).ne'
    have hinv : HasDerivWithinAt (fun s => 1 - 1 / f s)
        ((f t ^ 2 - f t) / f t ^ 2) (Ici t) t := by
      have h1 := (hf_deriv t ht).inv hft0
      have h2 := (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).sub h1
      convert h2 using 1
      · funext s; simp [one_div]
      · field_simp; ring
    convert hinv.mul (hexp_neg_deriv t) using 1
    field_simp
    ring
  have hftc_q := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (hq_cont.mono Icc_subset_Ici_self)
    (fun s hs => (hq_deriv s hs.1.le).mono Ioi_subset_Ici_self)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc_q
  have hq_const : q 1 = q 0 := by linarith
  simp only [q, hf0, neg_zero, Real.exp_zero, mul_one] at hq_const
  have h1 : 1 - 1 / f 1 = (1 / 2) * Real.exp 1 := by
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hmul := congrArg (fun z => z * Real.exp 1) hq_const
    rw [mul_assoc, mul_comm (Real.exp (-1)), he, mul_one] at hmul
    linarith
  have hf1_pos : 0 < f 1 := hf_pos 1 zero_le_one
  have hinv_pos : 0 < 1 / f 1 := one_div_pos.mpr hf1_pos
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  linarith

end DrugSanctuaryBranchingCompleteTest
