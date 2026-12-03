/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction
import Mathlib.Tactic.NormNum

/-! Tests for the leukaemic stem cell extinction threshold: a concrete model with an
`x`-independent return rate, the threshold on both sides and at equality, the conjugate rate on
both sides of `ρd`, and the eigenvalue of the linearization at zero. -/

open Set Filter Topology
open Domains.Biology.CancerGenomics.LeukaemicStemCellExtinction

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.LeukaemicStemCellExtinction

/-- Non-vacuity witness: `ρd = b = 1`, `α(x, A) = a / (1 + A)` and `ω(y) = 1 / (1 + y)`. -/
noncomputable def exampleModel (a : ℝ) (ha : 0 < a) : Model where
  ρd := 1
  b := 1
  α _ A := a / (1 + A)
  ω y := 1 / (1 + y)
  ρd_pos := one_pos
  b_pos := one_pos
  α_continuousOn := by
    change ContinuousOn (fun p : ℝ × ℝ => a / (1 + p.2)) _
    exact continuousOn_const.div (continuousOn_const.add continuous_snd.continuousOn)
      fun p hp => by have : (0 : ℝ) ≤ p.2 := hp.2; positivity
  α_pos _ _ A hA := by positivity
  α_strictAntiOn _ _ A hA A' hA' h :=
    div_lt_div_of_pos_left ha (by have : (0 : ℝ) ≤ A := hA; positivity) (by linarith)
  α_tendsto _ _ := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  ω_continuousOn := continuousOn_const.div (continuousOn_const.add continuousOn_id)
    fun y hy => by have : (0 : ℝ) ≤ y := hy; positivity
  ω_pos y hy := by positivity
  ω_strictAntiOn y hy y' hy' h :=
    div_lt_div_of_pos_left one_pos (by have : (0 : ℝ) ≤ y := hy; positivity) (by linarith)
  ω_tendsto := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)

/-- With `ρd = b = 1` the conjugate rate is `1`, so the threshold reads `ℛ > 1 ↔ a > 1`. -/
theorem example_threshold (a : ℝ) (ha : 0 < a) :
    1 < (exampleModel a ha).reproductionNumber ↔ 1 < a := by
  have h := (exampleModel a ha).one_lt_reproductionNumber_iff_of_const (a := a)
    fun _ _ => by simp [exampleModel]
  rwa [show (exampleModel a ha).ρd = 1 from rfl, show (exampleModel a ha).b = 1 from rfl,
    conjugateRate_self one_pos] at h

/-- At `a = 1` the reproduction number is exactly `1`. -/
example : (exampleModel 1 one_pos).reproductionNumber = 1 := by
  simp [Model.reproductionNumber, Model.reproductionIntegral, exampleModel]

/-- Above the threshold (`a = 2`, `ℛ > 1`): a nonzero steady state exists, and the eigenvalue of
the linearization at zero is positive. -/
example :
    (∃ A Ω, (exampleModel 2 two_pos).IsSteadyState A Ω ∧
        ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0)) ∧
      ∀ lam, charFun 1 1 1 (fun _ => 2) lam = 0 → 0 < lam := by
  have hR : 1 < (exampleModel 2 two_pos).reproductionNumber :=
    (example_threshold 2 two_pos).2 one_lt_two
  refine ⟨(exampleModel 2 two_pos).exists_nonzero_steadyState_iff.2 hR, fun lam hlam => ?_⟩
  have h := (exampleModel 2 two_pos).zero_eigenvalue_pos_iff (lam := lam)
    (by simpa [exampleModel] using hlam)
  exact h.2 hR

/-- At the threshold (`a = 1`, `ℛ = 1`): zero is the only steady state, and the eigenvalue of
the linearization at zero is exactly `0`. -/
example :
    (¬ ∃ A Ω, (exampleModel 1 one_pos).IsSteadyState A Ω ∧
        ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0)) ∧
      ∀ lam, charFun 1 1 1 (fun _ => 1) lam = 0 → lam = 0 := by
  refine ⟨fun h => ?_, fun lam hlam => ?_⟩
  · have := (exampleModel 1 one_pos).exists_nonzero_steadyState_iff.1 h
    exact (lt_irrefl _) ((example_threshold 1 one_pos).1 this)
  · have h0 : charFun 1 1 1 (fun _ => (1 : ℝ)) 0 = 0 := by simp [charFun]
    exact (strictMono_charFun one_pos one_pos continuousOn_const
      (fun _ _ => one_pos)).injective (hlam.trans h0.symm)

/-- Below the threshold (`a = 1/2`, `ℛ < 1`): zero is the only steady state, and the eigenvalue
of the linearization at zero is negative. -/
example :
    (¬ ∃ A Ω, (exampleModel (1 / 2) one_half_pos).IsSteadyState A Ω ∧
        ¬ (A = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, Ω x = 0)) ∧
      ∀ lam, charFun 1 1 1 (fun _ => 1 / 2) lam = 0 → lam < 0 := by
  have hR : ¬ 1 < (exampleModel (1 / 2) one_half_pos).reproductionNumber := by
    rw [example_threshold]; norm_num
  refine ⟨fun h => hR ((exampleModel (1 / 2) one_half_pos).exists_nonzero_steadyState_iff.1 h),
    fun lam hlam => ?_⟩
  have hint : (∫ x in (0 : ℝ)..1,
      (1 / 2 : ℝ) * Real.exp ((1 / 1) * ∫ _ in (0 : ℝ)..x, (1 - 1 / 2 : ℝ))) < 1 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hle : (∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.exp ((1 / 1) * (x * (1 - 1 / 2)))) ≤
        ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.exp (1 / 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
        fun x hx => ?_
      gcongr
      nlinarith [hx.2]
    have hexp : Real.exp (1 / 2) < 2 := by
      have h1 := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
      have h2 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    linarith
  exact (charFun_root_neg_iff (b := 1) one_pos one_pos continuousOn_const
    (fun _ _ => one_half_pos) hlam).2 hint

/-- The conjugate rate lies on the other side of `ρd` from `b`: for `ρd = 1, b = 2` it is below
`1`, since `∫₀¹ eˣ dx = e - 1 > 1`; for `ρd = 2, b = 1` it is above `2`, since
`∫₀¹ 2 e^{-x/2} dx < 2`. -/
example : conjugateRate 1 2 < 1 ∧ 2 < conjugateRate 2 1 := by
  constructor
  · refine (lt_integral_const_iff one_pos two_pos 1).1 ?_
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
    have : (∫ x in (0 : ℝ)..1, (1 : ℝ) * Real.exp ((1 / 1) * ∫ _ in (0 : ℝ)..x, ((2 : ℝ) - 1))) =
        Real.exp 1 - 1 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, div_one,
        show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_exp x)
        (Real.continuous_exp.intervalIntegrable 0 1), Real.exp_zero]
    rw [this]; linarith
  · have hnot : ¬ conjugateRate 2 1 < 2 := by
      rw [← lt_integral_const_iff two_pos one_pos 2, not_lt]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hlt : (∫ x in (0 : ℝ)..1, (2 : ℝ) * Real.exp ((1 / 2) * (x * (1 - 2)))) <
          ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
        refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
          (Continuous.continuousOn (by fun_prop)) continuousOn_const (fun x hx => ?_)
          ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
        · have : Real.exp ((1 / 2) * (x * (1 - 2))) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [hx.1])
          linarith
        · have : Real.exp ((1 / 2) * (1 * (1 - 2))) < 1 := by
            rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
          linarith
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hlt
      exact hlt.le
    rcases conjugateRate_spec (ρd := 2) (b := 1) two_pos one_pos with ⟨-, -, hF⟩ | ⟨-, h⟩
    · refine lt_of_le_of_ne (not_lt.1 hnot) fun h2 => ?_
      rw [← h2] at hF
      -- `2 e^{-1} = e^{-1/2}` would give `e^{1/2} = 2`, but `e^{1/2} < 2`
      have hexp : Real.exp (1 / 2) < 2 := by
        have h1 := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
        have h2 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have hsplit : Real.exp (-1 / 2) = Real.exp (-2 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      rw [one_mul, hsplit] at hF
      have hpos := Real.exp_pos (-2 / 2)
      have : Real.exp (1 / 2) = 2 := mul_left_cancel₀ hpos.ne' (by linarith)
      linarith
    · norm_num at h

/-- The zero steady state is a time-independent solution (`Model.isSolution_const_iff`). -/
example (a : ℝ) (ha : 0 < a) :
    (exampleModel a ha).IsSolution (fun _ => 0) (fun _ _ => 0) :=
  ((exampleModel a ha).isSolution_const_iff 0 fun _ => 0).2 (exampleModel a ha).isSteadyState_zero

end DomainsTest.Biology.CancerGenomics.LeukaemicStemCellExtinction
