/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: @toskua, Codex -/

module

import MathlibExt.Algebra.Category.ModuleCat.RegularElementProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases
public meta import Lean.Elab.Tactic.Omega

/-!
# Ordered right quotients for two noncommuting regular matrices

Over two-by-two integer matrices take a = diag(2,1) and
b = [[1,1],[0,3]]. Both left-multiplication maps are injective, but
(ab)₀₁ = 2 while (ba)₀₁ = 1. The class of ba is therefore nonzero
modulo (ab)R, although it is zero modulo (ba)R.

The ordered exact sequence sends the nonzero class of E₁₁ modulo bR
to its nonzero class modulo (ab)R and then to zero modulo aR.
The class of E₀₀ has nonzero image in R/aR. The ring has carrier
universe zero while the cyclic right modules use lifted carrier one.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits ModuleCat.RegularElement

namespace MathlibExtTest.RegularElementProduct

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private def a : R := !![2, 0; 0, 1]
private def b : R := !![1, 1; 0, 3]
private def E₀₀ : R := Matrix.single 0 0 1
private def E₁₁ : R := Matrix.single 1 1 1

private lemma a_leftRegular : IsLeftRegular a := by
  intro x y h
  have h₀ (j : Fin 2) : 2 * x 0 j = 2 * y 0 j := by
    simpa [a, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun m : R => m 0 j) h
  have h₁ (j : Fin 2) : x 1 j = y 1 j := by
    simpa [a, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun m : R => m 1 j) h
  ext i j
  fin_cases i
  · exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (h₀ j)
  · exact h₁ j

private lemma b_leftRegular : IsLeftRegular b := by
  intro x y h
  have h₁ (j : Fin 2) : x 1 j = y 1 j := by
    have hv : 3 * x 1 j = 3 * y 1 j := by
      simpa [b, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun m : R => m 1 j) h
    exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) hv
  ext i j
  fin_cases i
  · have hv : x 0 j + x 1 j = y 0 j + y 1 j := by
      simpa [b, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun m : R => m 0 j) h
    rw [h₁ j] at hv
    exact add_right_cancel hv
  · exact h₁ j

private lemma ab_entry : (a * b) 0 1 = 2 := by decide
private lemma ba_entry : (b * a) 0 1 = 1 := by decide

private lemma products_ne : a * b ≠ b * a := by
  intro h
  have hv := congrArg (fun m : R => m 0 1) h
  rw [ab_entry, ba_entry] at hv
  exact (by decide : (2 : ℤ) ≠ 1) hv

private lemma ba_not_right_multiple (r : R) : (a * b) * r ≠ b * a := by
  intro h
  have hv : 2 * r 0 1 + 2 * r 1 1 = 1 := by
    simpa [a, b, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun m : R => m 0 1) h
  omega

private abbrev Qb := quotient.{0, 1} R b
private abbrev Qab := quotient.{0, 1} R (a * b)
private abbrev Qa := quotient.{0, 1} R a
private abbrev S := quotientProductSequence.{0, 1} R a b
private abbrev inclusion : Qb ⟶ Qab := quotientProductInclusion.{0, 1} R a b
private abbrev projection : Qab ⟶ Qa := quotientProductProjection.{0, 1} R a b

private lemma shortExact : S.ShortExact :=
  quotientProductSequence_shortExact.{0, 1} R a b a_leftRegular

private def inputClass : Qb := quotientClass.{0, 1} R b E₁₁

private lemma inputClass_ne_zero : inputClass ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := (quotientClass_eq_zero_iff.{0, 1} R b E₁₁).1 h
  have hv : 3 * r 1 1 = 1 := by
    simpa [b, E₁₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using
      congrArg (fun m : R => m 1 1) hr
  omega

private lemma a_mul_E₁₁ : a * E₁₁ = E₁₁ := by decide

private lemma inclusion_value : inclusion.hom inputClass =
    quotientClass.{0, 1} R (a * b) E₁₁ := by
  rw [inputClass, quotientProductInclusion_class, a_mul_E₁₁]

private lemma inclusion_value_ne_zero : inclusion.hom inputClass ≠ 0 := by
  intro h
  have hi : Mono inclusion := shortExact.mono_f
  have hx : inputClass = 0 := (ModuleCat.mono_iff_injective inclusion).1 hi
    (h.trans inclusion.hom.map_zero.symm)
  exact inputClass_ne_zero hx

private lemma targetClass_ne_zero : quotientClass.{0, 1} R a E₀₀ ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := (quotientClass_eq_zero_iff.{0, 1} R a E₀₀).1 h
  have hv : 2 * r 0 0 = 1 := by
    simpa [a, E₀₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using
      congrArg (fun m : R => m 0 0) hr
  omega

example : IsLeftRegular a ∧ IsLeftRegular b := ⟨a_leftRegular, b_leftRegular⟩

example : a * b ≠ b * a := products_ne

example : S.ShortExact := shortExact

example : quotientClass.{0, 1} R (a * b) (b * a) ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := (quotientClass_eq_zero_iff.{0, 1} R (a * b) (b * a)).1 h
  exact ba_not_right_multiple r hr

example : quotientClass.{0, 1} R (b * a) (b * a) = 0 :=
  (quotientClass_eq_zero_iff.{0, 1} R (b * a) (b * a)).2 ⟨1, mul_one _⟩

example : inputClass ≠ 0 := inputClass_ne_zero

example : inclusion.hom inputClass = quotientClass.{0, 1} R (a * b) E₁₁ := inclusion_value

example : inclusion.hom inputClass ≠ 0 := inclusion_value_ne_zero

example : projection.hom (inclusion.hom inputClass) = 0 :=
  ConcreteCategory.congr_hom S.zero inputClass

example : projection.hom (quotientClass.{0, 1} R (a * b) E₀₀) =
    quotientClass.{0, 1} R a E₀₀ :=
  quotientProductProjection_class.{0, 1} R a b E₀₀

example : projection.hom (quotientClass.{0, 1} R (a * b) E₀₀) ≠ 0 := by
  rw [quotientProductProjection_class]
  exact targetClass_ne_zero

example :
    (((quotientProductPresentationMapOfRegular.{0, 1} R a b a_leftRegular b_leftRegular).hom.τ₂).hom
      (ULift.up (MulOpposite.op E₀₀))).down.unop 0 0 = 2 := by
  change ((leftMultiplication.{0, 1} R a).hom (ULift.up (MulOpposite.op E₀₀))).down.unop 0 0 = 2
  rw [leftMultiplication_unop_apply]
  decide

end MathlibExtTest.RegularElementProduct
