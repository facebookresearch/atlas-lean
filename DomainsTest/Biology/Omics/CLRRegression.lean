/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CLRRegression
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for compositional bias of CLR regression -/

public section

namespace DomainsTest.Biology.Omics.CLRRegression

open Finset Matrix MeasureTheory MathlibExt.Biology.Omics.Normalization
open MathlibExt.Probability.Statistics.LinearModel Domains.Biology.Omics.CLRRegression
open scoped BigOperators

/-- One component leaves no CLR signal even with a nonzero model residual. -/
theorem singleton_clr (X Y : PosComposition Unit) (z θ δ e : ℝ)
    (hx : Real.log (X.1 ()) = z * θ + δ)
    (hy : Real.log (Y.1 () / Y.1 ()) = Real.log (X.1 () / X.1 ()) + e) : clr Y () = 0 := by
  simpa [dotProduct, Fintype.expect_const] using
    clr_eq_centered_regression X Y (fun _ : Unit ↦ z) (fun _ _ ↦ θ) (fun _ ↦ δ) (fun _ ↦ e)
      (by rintro ⟨⟩; simpa using hy) (by rintro ⟨⟩; simpa [dotProduct] using hx) ()

-- Two samples (u = 0 and u = 1), with an intercept. Only the second component changes:
-- its log absolute abundance rises by four, while that of the first stays zero.
private def design : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 1]
private def coef : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![4, 0]]
private noncomputable def abundance (s : Fin 2) : PosComposition (Fin 2) :=
  ⟨![1, Real.exp (4 * (s.val : ℝ))], fun i ↦ by fin_cases i <;> simp [Real.exp_pos]⟩

-- The unchanged first component nevertheless has fitted CLR slope -2, not 0.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    olsEstimator design (fun s ↦ clr (abundance s) 0) 0 = -2 := by
  have hZ : IsUnit (designᵀ * design) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    norm_num [design, Matrix.mul_apply, Fin.sum_univ_two]
  have hmodel : ∀ s i, Real.log ((abundance s).1 i) = design s ⬝ᵥ coef i + 0 := by
    intro s i
    fin_cases s <;> fin_cases i <;>
      norm_num [abundance, design, coef, dotProduct, Fin.sum_univ_two]
  have hb := integral_olsEstimator_clr_sub_coef (μ := μ) design hZ
    (fun _ ↦ abundance) (fun _ ↦ abundance) coef (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (by simp) (Filter.Eventually.of_forall fun _ ↦ hmodel) 0 0
  norm_num [coef, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two] at hb
  exact hb

-- A nonzero observation error need not be mean zero: take both absolute abundances equal
-- to one, but observe (1, exp 4). With zero model coefficients and residuals, the centered
-- observation error of the first component is exactly -2, even for a deterministic sample.
example :
    let X := abundance 0
    let Y := abundance 1
    let e := fun j ↦ Real.log (Y.1 j / ∑ l, Y.1 l) - Real.log (X.1 j / ∑ l, X.1 l)
    e 0 - (𝔼 j, e j) = -2 := by
  intro X Y e
  have ho (j : Fin 2) : Real.log (Y.1 j / ∑ l, Y.1 l) = Real.log (X.1 j / ∑ l, X.1 l) + e j := by
    dsimp [e]
    abel
  have hm (j : Fin 2) : Real.log (X.1 j) = (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ 0) + 0 := by
    fin_cases j <;> norm_num [X, abundance, dotProduct]
  have h := clr_eq_centered_regression X Y (fun _ : Unit ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) e ho hm 0
  norm_num [clr, Y, abundance, Fin.sum_univ_two, dotProduct] at h
  exact h.symm

end DomainsTest.Biology.Omics.CLRRegression
