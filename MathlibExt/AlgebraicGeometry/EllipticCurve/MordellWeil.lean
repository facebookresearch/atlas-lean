/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.NumberTheory.NumberField.Basic
public import MathlibExt.RingTheory.DedekindDomain.SelmerGroup

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.Tactic

/-!
# Mordell–Weil theorem for elliptic curves

This file proves finite generation of the rational points of an elliptic curve over a number field,
using complete 2-descent and height descent.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilWanted

open scoped nonZeroDivisors NumberField


open Polynomial
open scoped Polynomial.Bivariate

universe u

variable {F : Type u} [Field F]

private lemma completeSquare (W : WeierstrassCurve.Affine F) (x y : F) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 -
        W.twoTorsionPolynomial.toPoly.eval x =
      4 * W.polynomial.evalEval x y := by
  rw [W.eval_toPoly_twoTorsionPolynomial, W.evalEval_polynomial]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

private lemma addPolynomialCompleteSquare (W : WeierstrassCurve.Affine F)
    (x y l e : F) :
    (2 * (l * (e - x) + y) + W.a₁ * e + W.a₃) ^ 2 -
        W.twoTorsionPolynomial.toPoly.eval e =
      4 * (W.addPolynomial x y l).eval e := by
  rw [W.eval_toPoly_twoTorsionPolynomial, W.addPolynomial_eq]
  simp only [Cubic.toPoly, eval_neg, eval_add, eval_mul,
    eval_pow, eval_C, eval_X]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

private lemma addPolynomialDerivativeCompleteSquare (W : WeierstrassCurve.Affine F)
    (x y l e : F) :
    4 * (W.addPolynomial x y l).derivative.eval e =
      2 * (2 * (l * (e - x) + y) + W.a₁ * e + W.a₃) *
          (2 * l + W.a₁) -
        W.twoTorsionPolynomial.toPoly.derivative.eval e := by
  rw [W.addPolynomial_eq]
  simp only [Cubic.toPoly, derivative_neg, derivative_add,
    derivative_mul, derivative_pow, derivative_X, derivative_C, eval_neg,
    eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_zero, eval_one,
    Nat.cast_ofNat]
  simp only [WeierstrassCurve.twoTorsionPolynomial,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

private lemma addProductSquare [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e x₁ y₁ x₂ y₂ : F)
    (he : W.twoTorsionPolynomial.toPoly.IsRoot e)
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂))
    (h2 : (2 : F) ≠ 0) :
    ∃ r : F,
      (x₁ - e) * (x₂ - e) *
          (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) - e) = r ^ 2 := by
  let l := W.slope x₁ x₂ y₁ y₂
  let x₃ := W.addX x₁ x₂ l
  have hfactor := congrArg (Polynomial.eval e)
    (W.addPolynomial_slope h₁.1 h₂.1 hxy)
  simp only [eval_neg, eval_mul, eval_sub, eval_X, eval_C] at hfactor
  have hroot : W.twoTorsionPolynomial.toPoly.eval e = 0 := he
  have hsq := addPolynomialCompleteSquare W x₁ y₁ l e
  rw [hroot, sub_zero, hfactor] at hsq
  let g := 2 * (l * (e - x₁) + y₁) + W.a₁ * e + W.a₃
  change g ^ 2 = 4 * -((e - x₁) * (e - x₂) * (e - x₃)) at hsq
  have hfour : 4 * ((x₁ - e) * (x₂ - e) * (x₃ - e)) = g ^ 2 := by
    calc
      4 * ((x₁ - e) * (x₂ - e) * (x₃ - e)) =
          4 * -((e - x₁) * (e - x₂) * (e - x₃)) := by ring
      _ = g ^ 2 := hsq.symm
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  refine ⟨g / 2, ?_⟩
  change (x₁ - e) * (x₂ - e) * (x₃ - e) = (g / 2) ^ 2
  calc
    (x₁ - e) * (x₂ - e) * (x₃ - e) =
        (4 * ((x₁ - e) * (x₂ - e) * (x₃ - e))) / 4 := by
      field_simp [h4]
    _ = g ^ 2 / 4 := by rw [hfour]
    _ = (g / 2) ^ 2 := by
      field_simp [h2, h4]
      ring

private lemma addProductAtRoot [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' x₁ y₁ x₂ y₂ : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e) * (X - C e') * (X - C e''))
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂))
    (hx₁ : x₁ = e) (h2 : (2 : F) ≠ 0) :
    (e - e') * (e - e'') =
      (x₂ - e) *
        (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) - e) := by
  let l := W.slope x₁ x₂ y₁ y₂
  let x₃ := W.addX x₁ x₂ l
  subst x₁
  have he : W.twoTorsionPolynomial.toPoly.IsRoot e := by
    rw [hfactor, IsRoot.def]
    simp
  have hroot : W.twoTorsionPolynomial.toPoly.eval e = 0 := he
  have hpoint := completeSquare W e y₁
  rw [h₁.1, mul_zero, hroot, sub_zero] at hpoint
  have hg0 : 2 * y₁ + W.a₁ * e + W.a₃ = 0 := sq_eq_zero_iff.mp hpoint
  have hline0 : 2 * (l * (e - e) + y₁) + W.a₁ * e + W.a₃ = 0 := by
    rw [sub_self, mul_zero, zero_add]
    exact hg0
  have hder := congrArg (Polynomial.eval e)
    (W.derivative_addPolynomial_slope h₁.1 h₂.1 hxy)
  simp only [eval_neg, eval_add, eval_mul, eval_sub, eval_X, eval_C] at hder
  have hcomp := addPolynomialDerivativeCompleteSquare W e y₁ l e
  rw [hline0, mul_zero, zero_mul, zero_sub, hder] at hcomp
  have htder : W.twoTorsionPolynomial.toPoly.derivative.eval e =
      4 * (e - e') * (e - e'') := by
    rw [hfactor]
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X,
      zero_mul, zero_add, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      eval_zero, eval_one]
    ring
  rw [htder] at hcomp
  simp only [sub_self, zero_mul, zero_add] at hcomp
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  apply mul_left_cancel₀ h4
  linear_combination hcomp

private lemma addProductAtThirdRoot [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' x₁ y₁ x₂ y₂ : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e) * (X - C e') * (X - C e''))
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂))
    (hx₃ : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) = e)
    (h2 : (2 : F) ≠ 0) :
    (e - e') * (e - e'') = (x₁ - e) * (x₂ - e) := by
  let l := W.slope x₁ x₂ y₁ y₂
  let x₃ := W.addX x₁ x₂ l
  let y₃ := W.negAddY x₁ x₂ y₁ l
  have he : W.twoTorsionPolynomial.toPoly.IsRoot e := by
    rw [hfactor, IsRoot.def]
    simp
  have hroot : W.twoTorsionPolynomial.toPoly.eval e = 0 := he
  have hx3' : x₃ = e := hx₃
  have hthird : W.Equation x₃ y₃ := W.equation_negAdd h₁.1 h₂.1 hxy
  have hpoint := completeSquare W x₃ y₃
  rw [hthird, mul_zero, hx3', hroot, sub_zero] at hpoint
  have hg0 : 2 * y₃ + W.a₁ * e + W.a₃ = 0 := sq_eq_zero_iff.mp hpoint
  have hline0 : 2 * (l * (e - x₁) + y₁) + W.a₁ * e + W.a₃ = 0 := by
    have hg0' := hg0
    change 2 * (l * (x₃ - x₁) + y₁) + W.a₁ * e + W.a₃ = 0 at hg0'
    rw [hx3'] at hg0'
    exact hg0'
  have hder := congrArg (Polynomial.eval e)
    (W.derivative_addPolynomial_slope h₁.1 h₂.1 hxy)
  simp only [eval_neg, eval_add, eval_mul, eval_sub, eval_X, eval_C] at hder
  have hcomp := addPolynomialDerivativeCompleteSquare W x₁ y₁ l e
  rw [hline0, mul_zero, zero_mul, zero_sub, hder] at hcomp
  have htder : W.twoTorsionPolynomial.toPoly.derivative.eval e =
      4 * (e - e') * (e - e'') := by
    rw [hfactor]
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X,
      zero_mul, zero_add, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      eval_zero, eval_one]
    ring
  rw [htder, hx₃] at hcomp
  simp only [sub_self, mul_zero, add_zero] at hcomp
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  apply mul_left_cancel₀ h4
  linear_combination hcomp

private lemma addProductAtSecondRoot [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' x₁ y₁ x₂ y₂ : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e) * (X - C e') * (X - C e''))
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂))
    (hx₂ : x₂ = e) (h2 : (2 : F) ≠ 0) :
    (e - e') * (e - e'') =
      (x₁ - e) *
        (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) - e) := by
  have hxy' : ¬(x₂ = x₁ ∧ y₂ = W.negY x₁ y₁) := by
    rintro ⟨hx, hy⟩
    apply hxy
    refine ⟨hx.symm, ?_⟩
    rw [hx, hy, W.negY_negY]
  have hs := addProductAtRoot W e e' e'' x₂ y₂ x₁ y₁
    hfactor h₂ h₁ hxy' hx₂ h2
  have hcomm :
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ +
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := add_comm _ _
  rw [WeierstrassCurve.Affine.Point.add_some hxy,
    WeierstrassCurve.Affine.Point.add_some hxy'] at hcomm
  have hx3 := (WeierstrassCurve.Affine.Point.some.inj hcomm).1
  rw [hx3]
  exact hs

private abbrev SquareClass (F : Type*) [Field F] :=
  Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range

private def squareClass (a : F) (ha : a ≠ 0) : SquareClass F :=
  (QuotientGroup.mk' (powMonoidHom 2 : Fˣ →* Fˣ).range) (Units.mk0 a ha)

private lemma squareClass_mul (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    squareClass a ha * squareClass b hb =
      squareClass (a * b) (mul_ne_zero ha hb) := by
  change (QuotientGroup.mk' (powMonoidHom 2 : Fˣ →* Fˣ).range)
      (Units.mk0 a ha) *
    (QuotientGroup.mk' (powMonoidHom 2 : Fˣ →* Fˣ).range)
      (Units.mk0 b hb) = _
  rw [← map_mul]
  congr 1
  apply Units.ext
  rfl

private lemma squareClass_sq_eq_one (q : SquareClass F) : q * q = 1 := by
  let m := QuotientGroup.mk' (powMonoidHom 2 : Fˣ →* Fˣ).range
  have hq : m (Quotient.out q) = q := Quotient.out_eq q
  rw [← hq, ← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨Quotient.out q, by simp only [powMonoidHom_apply, pow_two]⟩

private lemma squareClass_inv_eq_self (q : SquareClass F) : q⁻¹ = q := by
  exact inv_eq_of_mul_eq_one_right (squareClass_sq_eq_one q)

private lemma squareClass_pow_two (r : F) (hr : r ≠ 0) :
    squareClass (r ^ 2) (pow_ne_zero 2 hr) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.mk0 r hr, ?_⟩
  apply Units.ext
  rfl

private lemma squareClass_product_eq_one (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : ∃ r : F, a * b * c = r ^ 2) :
    squareClass a ha * squareClass b hb * squareClass c hc = 1 := by
  rcases h with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num)] at hr
    exact mul_ne_zero (mul_ne_zero ha hb) hc (hr.trans rfl)
  rw [squareClass_mul, squareClass_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.mk0 r hr0, ?_⟩
  apply Units.ext
  exact hr.symm

private lemma eq_mul_of_mul_mul_eq_one {G : Type*} [CommGroup G] (a b c : G)
    (hc : c * c = 1) (h : a * b * c = 1) : c = a * b := by
  calc
    c = c * 1 := (mul_one c).symm
    _ = c * (a * b * c) := by rw [h]
    _ = (c * c) * (a * b) := by ac_rfl
    _ = a * b := by rw [hc, one_mul]

private lemma negY_eq_self_of_root (W : WeierstrassCurve.Affine F) (e y : F)
    (he : W.twoTorsionPolynomial.toPoly.IsRoot e)
    (h : W.Nonsingular e y) : y = W.negY e y := by
  have hsq := completeSquare W e y
  rw [he, h.1, mul_zero, sub_zero] at hsq
  have hzero : 2 * y + W.a₁ * e + W.a₃ = 0 := sq_eq_zero_iff.mp hsq
  rw [WeierstrassCurve.Affine.negY]
  linear_combination hzero

private lemma point_eq_of_root_x (W : WeierstrassCurve.Affine F)
    (e y₁ y₂ : F) (he : W.twoTorsionPolynomial.toPoly.IsRoot e)
    (h₁ : W.Nonsingular e y₁) (h₂ : W.Nonsingular e y₂) :
    WeierstrassCurve.Affine.Point.some e y₁ h₁ =
      WeierstrassCurve.Affine.Point.some e y₂ h₂ := by
  classical
  let P := WeierstrassCurve.Affine.Point.some e y₁ h₁
  let Q := WeierstrassCurve.Affine.Point.some e y₂ h₂
  have hQ : -Q = Q := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    have hy : W.negY e y₂ = y₂ :=
      (negY_eq_self_of_root W e y₂ he h₂).symm
    change WeierstrassCurve.Affine.Point.some e (W.negY e y₂) _ =
      WeierstrassCurve.Affine.Point.some e y₂ h₂
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, hy⟩
  rcases (WeierstrassCurve.Affine.Point.X_eq_iff (W := W)).mp rfl with h | h
  · exact h
  · rw [hQ] at h
    exact h

private noncomputable def delta [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' : F) (he' : e ≠ e') (he'' : e ≠ e'') :
    W.Point → SquareClass F
  | 0 => 1
  | .some x _ _ =>
      if hx : x = e then
        squareClass ((e - e') * (e - e''))
          (mul_ne_zero (sub_ne_zero.mpr he') (sub_ne_zero.mpr he''))
      else squareClass (x - e) (sub_ne_zero.mpr hx)

private lemma delta_zero [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' : F) (he' : e ≠ e') (he'' : e ≠ e'') :
    delta W e e' e'' he' he'' 0 = 1 := rfl

private lemma delta_some_of_eq [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' x y : F) (he' : e ≠ e') (he'' : e ≠ e'')
    (h : W.Nonsingular x y) (hx : x = e) :
    delta W e e' e'' he' he'' (.some x y h) =
      squareClass ((e - e') * (e - e''))
        (mul_ne_zero (sub_ne_zero.mpr he') (sub_ne_zero.mpr he'')) := by
  simp only [delta, dite_eq_left hx]

private lemma delta_some_of_ne [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' x y : F) (he' : e ≠ e') (he'' : e ≠ e'')
    (h : W.Nonsingular x y) (hx : x ≠ e) :
    delta W e e' e'' he' he'' (.some x y h) =
      squareClass (x - e) (sub_ne_zero.mpr hx) := by
  simp only [delta, dite_eq_right hx]

private lemma delta_neg [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' : F) (he' : e ≠ e') (he'' : e ≠ e'') (P : W.Point) :
    delta W e e' e'' he' he'' (-P) = delta W e e' e'' he' he'' P := by
  cases P with
  | zero => rfl
  | some x y h =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      rfl

private lemma delta_product_add [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' x₁ y₁ x₂ y₂ : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e) * (X - C e') * (X - C e''))
    (he' : e ≠ e') (he'' : e ≠ e'')
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂))
    (h2 : (2 : F) ≠ 0) :
    delta W e e' e'' he' he'' (.some x₁ y₁ h₁) *
        delta W e e' e'' he' he'' (.some x₂ y₂ h₂) *
      delta W e e' e'' he' he''
        (.some (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂))
          (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂))
          (W.nonsingular_add h₁ h₂ hxy)) = 1 := by
  let l := W.slope x₁ x₂ y₁ y₂
  let x₃ := W.addX x₁ x₂ l
  let y₃ := W.addY x₁ x₂ y₁ l
  let h₃ : W.Nonsingular x₃ y₃ := W.nonsingular_add h₁ h₂ hxy
  let P : W.Point := .some x₁ y₁ h₁
  let Q : W.Point := .some x₂ y₂ h₂
  let R : W.Point := .some x₃ y₃ h₃
  have hsum : P + Q = R := WeierstrassCurve.Affine.Point.add_some hxy
  have he : W.twoTorsionPolynomial.toPoly.IsRoot e := by
    rw [hfactor, IsRoot.def]
    simp
  have hd : (e - e') * (e - e'') ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr he') (sub_ne_zero.mpr he'')
  by_cases hx₁ : x₁ = e
  · subst x₁
    have hx₂ : x₂ ≠ e := by
      intro hx₂
      subst x₂
      have hpq := point_eq_of_root_x W e y₁ y₂ he h₁ h₂
      have hyy := (WeierstrassCurve.Affine.Point.some.inj hpq).2
      apply hxy
      exact ⟨rfl, hyy.trans (negY_eq_self_of_root W e y₂ he h₂)⟩
    have hx₃ : x₃ ≠ e := by
      intro hx₃
      let h₃e : W.Nonsingular e y₃ := hx₃ ▸ h₃
      let Re : W.Point := .some e y₃ h₃e
      have hPRe : P = Re := point_eq_of_root_x W e y₁ y₃ he h₁ h₃e
      have hReR : Re = R := by
        change WeierstrassCurve.Affine.Point.some e y₃ h₃e =
          WeierstrassCurve.Affine.Point.some x₃ y₃ h₃
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx₃.symm, rfl⟩
      have hPR : P = R := hPRe.trans hReR
      have hadd : P + Q = P := hsum.trans hPR.symm
      have hQ0 : Q = 0 := add_left_cancel (show P + Q = P + 0 by
        simpa only [add_zero] using hadd)
      exact WeierstrassCurve.Affine.Point.some_ne_zero h₂ hQ0
    rw [delta_some_of_eq W e e' e'' e y₁ he' he'' h₁ rfl,
      delta_some_of_ne W e e' e'' x₂ y₂ he' he'' h₂ hx₂,
      delta_some_of_ne W e e' e'' x₃ y₃ he' he'' h₃ hx₃]
    apply squareClass_product_eq_one _ _ _ hd
      (sub_ne_zero.mpr hx₂) (sub_ne_zero.mpr hx₃)
    have hs := addProductAtRoot W e e' e'' e y₁ x₂ y₂
      hfactor h₁ h₂ hxy rfl h2
    change (e - e') * (e - e'') = (x₂ - e) * (x₃ - e) at hs
    refine ⟨(x₂ - e) * (x₃ - e), ?_⟩
    rw [hs]
    ring
  · by_cases hx₂ : x₂ = e
    · subst x₂
      have hx₃ : x₃ ≠ e := by
        intro hx₃
        let h₃e : W.Nonsingular e y₃ := hx₃ ▸ h₃
        let Re : W.Point := .some e y₃ h₃e
        have hQRe : Q = Re := point_eq_of_root_x W e y₂ y₃ he h₂ h₃e
        have hReR : Re = R := by
          change WeierstrassCurve.Affine.Point.some e y₃ h₃e =
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃
          rw [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hx₃.symm, rfl⟩
        have hQR : Q = R := hQRe.trans hReR
        have hadd : P + Q = Q := hsum.trans hQR.symm
        have hP0 : P = 0 := add_right_cancel (show P + Q = 0 + Q by
          simpa only [zero_add] using hadd)
        exact WeierstrassCurve.Affine.Point.some_ne_zero h₁ hP0
      rw [delta_some_of_ne W e e' e'' x₁ y₁ he' he'' h₁ hx₁,
        delta_some_of_eq W e e' e'' e y₂ he' he'' h₂ rfl,
        delta_some_of_ne W e e' e'' x₃ y₃ he' he'' h₃ hx₃]
      apply squareClass_product_eq_one _ _ _ (sub_ne_zero.mpr hx₁) hd
        (sub_ne_zero.mpr hx₃)
      have hs := addProductAtSecondRoot W e e' e'' x₁ y₁ e y₂
        hfactor h₁ h₂ hxy rfl h2
      change (e - e') * (e - e'') = (x₁ - e) * (x₃ - e) at hs
      refine ⟨(x₁ - e) * (x₃ - e), ?_⟩
      rw [hs]
      ring
    · by_cases hx₃ : x₃ = e
      · rw [delta_some_of_ne W e e' e'' x₁ y₁ he' he'' h₁ hx₁,
          delta_some_of_ne W e e' e'' x₂ y₂ he' he'' h₂ hx₂,
          delta_some_of_eq W e e' e'' x₃ y₃ he' he'' h₃ hx₃]
        apply squareClass_product_eq_one _ _ _ (sub_ne_zero.mpr hx₁)
          (sub_ne_zero.mpr hx₂) hd
        have hs := addProductAtThirdRoot W e e' e'' x₁ y₁ x₂ y₂
          hfactor h₁ h₂ hxy hx₃ h2
        refine ⟨(x₁ - e) * (x₂ - e), ?_⟩
        rw [hs]
        ring
      · rw [delta_some_of_ne W e e' e'' x₁ y₁ he' he'' h₁ hx₁,
          delta_some_of_ne W e e' e'' x₂ y₂ he' he'' h₂ hx₂,
          delta_some_of_ne W e e' e'' x₃ y₃ he' he'' h₃ hx₃]
        apply squareClass_product_eq_one _ _ _ (sub_ne_zero.mpr hx₁)
          (sub_ne_zero.mpr hx₂) (sub_ne_zero.mpr hx₃)
        exact addProductSquare W e x₁ y₁ x₂ y₂ he h₁ h₂ hxy h2


private lemma delta_add [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e) * (X - C e') * (X - C e''))
    (he' : e ≠ e') (he'' : e ≠ e'') (h2 : (2 : F) ≠ 0)
    (P Q : W.Point) :
    delta W e e' e'' he' he'' (P + Q) =
      delta W e e' e'' he' he'' P * delta W e e' e'' he' he'' Q := by
  cases P with
  | zero =>
    change delta W e e' e'' he' he'' Q =
      1 * delta W e e' e'' he' he'' Q
    exact (one_mul (delta W e e' e'' he' he'' Q)).symm
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change delta W e e' e'' he' he'' (.some x₁ y₁ h₁) =
        delta W e e' e'' he' he'' (.some x₁ y₁ h₁) * 1
      exact (mul_one
        (delta W e e' e'' he' he'' (.some x₁ y₁ h₁))).symm
    | some x₂ y₂ h₂ns =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
          delta_zero]
        rcases hxy with ⟨rfl, hy⟩
        have hδ : delta W e e' e'' he' he''
            (.some x₁ y₁ h₁) =
            delta W e e' e'' he' he'' (.some x₁ y₂ h₂ns) := rfl
        rw [hδ, squareClass_sq_eq_one]
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        exact eq_mul_of_mul_mul_eq_one
          (delta W e e' e'' he' he'' (.some x₁ y₁ h₁))
          (delta W e e' e'' he' he'' (.some x₂ y₂ h₂ns))
          (delta W e e' e'' he' he''
            (.some (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂))
              (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂))
              (W.nonsingular_add h₁ h₂ns hxy)))
          (squareClass_sq_eq_one _)
          (delta_product_add W e e' e'' x₁ y₁ x₂ y₂ hfactor
            he' he'' h₁ h₂ns hxy h2)

private noncomputable def deltaHom [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e e' e'' : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e) * (X - C e') * (X - C e''))
    (he' : e ≠ e') (he'' : e ≠ e'') (h2 : (2 : F) ≠ 0) :
    W.Point →+ Additive (SquareClass F) where
  toFun P := Additive.ofMul (delta W e e' e'' he' he'' P)
  map_zero' := delta_zero W e e' e'' he' he''
  map_add' := delta_add W e e' e'' hfactor he' he'' h2

private lemma b₂_eq_of_twoTorsion_factor (W : WeierstrassCurve.Affine F)
    (e₁ e₂ e₃ : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃)) :
    W.b₂ = -4 * (e₁ + e₂ + e₃) := by
  have h := Cubic.b_of_eq (P := W.twoTorsionPolynomial)
    (Q := ⟨4, 4 * -(e₁ + e₂ + e₃),
      4 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃),
      4 * -(e₁ * e₂ * e₃)⟩) (by
        calc
          W.twoTorsionPolynomial.toPoly =
              C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃) := hfactor
          _ = Cubic.toPoly
              ⟨4, 4 * -(e₁ + e₂ + e₃),
                4 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃),
                4 * -(e₁ * e₂ * e₃)⟩ :=
            Cubic.C_mul_prod_X_sub_C_eq)
  simpa only [WeierstrassCurve.twoTorsionPolynomial] using h.trans (by ring)

private lemma exists_sq_of_squareClass_eq_one (a : F) (ha : a ≠ 0)
    (h : squareClass a ha = 1) : ∃ r : F, a = r ^ 2 := by
  have hm : Units.mk0 a ha ∈ (powMonoidHom 2 : Fˣ →* Fˣ).range :=
    (QuotientGroup.eq_one_iff _).mp h
  rcases hm with ⟨r, hr⟩
  refine ⟨(r : F), ?_⟩
  have hv := congrArg (fun u : Fˣ => (u : F)) hr
  change ((Units.mk0 a ha : Fˣ) : F) = (r : F) ^ 2
  simpa only [powMonoidHom_apply, Units.val_pow_eq_pow_val] using hv.symm

private lemma mwHalving_q_eq (r₁ r₂ r₃ v : F)
    (hv : r₁ * r₂ * r₃ = v) :
    (r₁ + r₂ + r₃) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - v =
      (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃) := by
  rw [← hv]
  ring

private lemma mwHalving_factor (x e₁ r₁ r₂ r₃ : F)
    (hr₁ : r₁ ^ 2 = x - e₁) :
    x + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - e₁ =
      (r₁ + r₂) * (r₁ + r₃) := by
  calc
    x + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - e₁ =
        (x - e₁) + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := by ring
    _ = r₁ ^ 2 + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := by rw [hr₁]
    _ = (r₁ + r₂) * (r₁ + r₃) := by ring

private lemma mwHalving_equation (x e₁ e₂ e₃ r₁ r₂ r₃ v : F)
    (hr₁ : r₁ ^ 2 = x - e₁) (hr₂ : r₂ ^ 2 = x - e₂)
    (hr₃ : r₃ ^ 2 = x - e₃) (hv : r₁ * r₂ * r₃ = v) :
    let t := r₁ * r₂ + r₁ * r₃ + r₂ * r₃
    let s := r₁ + r₂ + r₃
    let u := x + t
    let q := s * t - v
    q ^ 2 = (u - e₁) * (u - e₂) * (u - e₃) := by
  dsimp only
  rw [mwHalving_q_eq r₁ r₂ r₃ v hv]
  have hf₁ := mwHalving_factor x e₁ r₁ r₂ r₃ hr₁
  have hf₂ := mwHalving_factor x e₂ r₂ r₁ r₃ hr₂
  have hf₃ := mwHalving_factor x e₃ r₃ r₁ r₂ hr₃
  rw [hf₁]
  rw [show x + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - e₂ =
      (r₂ + r₁) * (r₂ + r₃) by
        calc
          _ = x + (r₂ * r₁ + r₂ * r₃ + r₁ * r₃) - e₂ := by ring
          _ = _ := hf₂]
  rw [show x + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - e₃ =
      (r₃ + r₁) * (r₃ + r₂) by
        calc
          _ = x + (r₃ * r₁ + r₃ * r₂ + r₁ * r₂) - e₃ := by ring
          _ = _ := hf₃]
  ring

private lemma mwHalving_add_ne_zero (x e₁ e₂ r₁ r₂ : F)
    (hr₁ : r₁ ^ 2 = x - e₁) (hr₂ : r₂ ^ 2 = x - e₂)
    (he : e₁ ≠ e₂) : r₁ + r₂ ≠ 0 := by
  intro h
  apply he
  have hs : r₁ = -r₂ := eq_neg_of_add_eq_zero_left h
  rw [hs] at hr₁
  have hsub : x - e₁ = x - e₂ := by
    calc
      x - e₁ = (-r₂) ^ 2 := hr₁.symm
      _ = r₂ ^ 2 := by ring
      _ = x - e₂ := hr₂
  calc
    e₁ = x - (x - e₁) := by ring
    _ = x - (x - e₂) := by rw [hsub]
    _ = e₂ := by ring

private lemma mwHalving_q_ne_zero (x e₁ e₂ e₃ r₁ r₂ r₃ v : F)
    (hr₁ : r₁ ^ 2 = x - e₁) (hr₂ : r₂ ^ 2 = x - e₂)
    (hr₃ : r₃ ^ 2 = x - e₃) (hv : r₁ * r₂ * r₃ = v)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    (r₁ + r₂ + r₃) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - v ≠ 0 := by
  rw [mwHalving_q_eq r₁ r₂ r₃ v hv]
  exact mul_ne_zero
    (mul_ne_zero (mwHalving_add_ne_zero x e₁ e₂ r₁ r₂ hr₁ hr₂ h₁₂)
      (mwHalving_add_ne_zero x e₁ e₃ r₁ r₃ hr₁ hr₃ h₁₃))
    (mwHalving_add_ne_zero x e₂ e₃ r₂ r₃ hr₂ hr₃ h₂₃)

private lemma mwHalving_derivative (W : WeierstrassCurve.Affine F)
    (x e₁ e₂ e₃ r₁ r₂ r₃ v : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (hr₁ : r₁ ^ 2 = x - e₁) (hr₂ : r₂ ^ 2 = x - e₂)
    (hr₃ : r₃ ^ 2 = x - e₃) (hv : r₁ * r₂ * r₃ = v) :
    let t := r₁ * r₂ + r₁ * r₃ + r₂ * r₃
    let s := r₁ + r₂ + r₃
    let u := x + t
    let q := s * t - v
    W.twoTorsionPolynomial.toPoly.derivative.eval u = 8 * s * q := by
  dsimp only
  rw [hfactor]
  simp only [derivative_mul, derivative_C, derivative_sub, derivative_X,
    zero_mul, zero_add, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    eval_zero, eval_one]
  have hf₁ := mwHalving_factor x e₁ r₁ r₂ r₃ hr₁
  have hf₂ := mwHalving_factor x e₂ r₂ r₁ r₃ hr₂
  have hf₃ := mwHalving_factor x e₃ r₃ r₁ r₂ hr₃
  have hq := mwHalving_q_eq r₁ r₂ r₃ v hv
  rw [hf₁, hq]
  rw [show x + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - e₂ =
      (r₂ + r₁) * (r₂ + r₃) by
        calc
          _ = x + (r₂ * r₁ + r₂ * r₃ + r₁ * r₃) - e₂ := by ring
          _ = _ := hf₂]
  rw [show x + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - e₃ =
      (r₃ + r₁) * (r₃ + r₂) by
        calc
          _ = x + (r₃ * r₁ + r₃ * r₂ + r₁ * r₂) - e₃ := by ring
          _ = _ := hf₃]
  ring

private lemma mwTangent_numerator (W : WeierstrassCurve.Affine F) (u y q : F)
    (hq : 2 * y + W.a₁ * u + W.a₃ = 2 * q) :
    4 * (3 * u ^ 2 + 2 * W.a₂ * u + W.a₄ - W.a₁ * y) =
      W.twoTorsionPolynomial.toPoly.derivative.eval u - 4 * W.a₁ * q := by
  calc
    4 * (3 * u ^ 2 + 2 * W.a₂ * u + W.a₄ - W.a₁ * y) =
        W.twoTorsionPolynomial.toPoly.derivative.eval u -
          2 * W.a₁ * (2 * y + W.a₁ * u + W.a₃) := by
      rw [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly]
      simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
        derivative_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_zero,
        eval_one, Nat.cast_ofNat]
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    _ = W.twoTorsionPolynomial.toPoly.derivative.eval u -
          2 * W.a₁ * (2 * q) := by rw [hq]
    _ = W.twoTorsionPolynomial.toPoly.derivative.eval u - 4 * W.a₁ * q := by ring

private lemma mwHalving_double [DecidableEq F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (x y e₁ e₂ e₃ r₁ r₂ r₃ : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : F) ≠ 0) (hP : W.Nonsingular x y)
    (hr₁ : r₁ ^ 2 = x - e₁) (hr₂ : r₂ ^ 2 = x - e₂)
    (hr₃ : r₃ ^ 2 = x - e₃)
    (hv : r₁ * r₂ * r₃ = (2 * y + W.a₁ * x + W.a₃) / 2) :
    ∃ Q : W.Point, Q + Q = .some x y hP := by
  let t := r₁ * r₂ + r₁ * r₃ + r₂ * r₃
  let s := r₁ + r₂ + r₃
  let v := (2 * y + W.a₁ * x + W.a₃) / 2
  let u := x + t
  let q := s * t - v
  let yq := q - (W.a₁ * u + W.a₃) / 2
  let ell := s - W.a₁ / 2
  have hv' : r₁ * r₂ * r₃ = v := hv
  have hqeq : q ^ 2 = (u - e₁) * (u - e₂) * (u - e₃) :=
    mwHalving_equation x e₁ e₂ e₃ r₁ r₂ r₃ v hr₁ hr₂ hr₃ hv'
  have hq0 : q ≠ 0 :=
    mwHalving_q_ne_zero x e₁ e₂ e₃ r₁ r₂ r₃ v hr₁ hr₂ hr₃ hv'
      h₁₂ h₁₃ h₂₃
  have hpoly : W.twoTorsionPolynomial.toPoly.eval u =
      4 * ((u - e₁) * (u - e₂) * (u - e₃)) := by
    rw [hfactor]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    ring
  have hcompleted : 2 * yq + W.a₁ * u + W.a₃ = 2 * q := by
    dsimp only [yq]
    field_simp [h2]
    ring
  have heq : W.Equation u yq := by
    change W.polynomial.evalEval u yq = 0
    have hc := completeSquare W u yq
    rw [hcompleted, hpoly, ← hqeq] at hc
    have hz : 4 * W.polynomial.evalEval u yq = 0 := by
      calc
        4 * W.polynomial.evalEval u yq =
            (2 * q) ^ 2 - 4 * q ^ 2 := hc.symm
        _ = 0 := by ring
    exact (mul_eq_zero.mp hz).resolve_left (by
      rw [show (4 : F) = 2 ^ 2 by norm_num]
      exact pow_ne_zero 2 h2)
  have hQ : W.Nonsingular u yq := W.equation_iff_nonsingular.mp heq
  have hden : yq - W.negY u yq = 2 * q := by
    rw [WeierstrassCurve.Affine.negY]
    linear_combination hcompleted
  have hden0 : yq - W.negY u yq ≠ 0 := by
    rw [hden]
    exact mul_ne_zero h2 hq0
  have hyq : yq ≠ W.negY u yq := sub_ne_zero.mp hden0
  have hder : W.twoTorsionPolynomial.toPoly.derivative.eval u = 8 * s * q :=
    mwHalving_derivative W x e₁ e₂ e₃ r₁ r₂ r₃ v hfactor
      hr₁ hr₂ hr₃ hv'
  have hslope : W.slope u u yq yq = ell := by
    rw [W.slope_of_Y_ne rfl hyq]
    apply (div_eq_iff hden0).2
    have hn := mwTangent_numerator W u yq q hcompleted
    rw [hder] at hn
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num]
      exact pow_ne_zero 2 h2
    apply mul_left_cancel₀ h4
    calc
      4 * (3 * u ^ 2 + 2 * W.a₂ * u + W.a₄ - W.a₁ * yq) =
          8 * s * q - 4 * W.a₁ * q := hn
      _ = 4 * (ell * (yq - W.negY u yq)) := by
        rw [hden]
        dsimp only [ell]
        field_simp [h2]
        ring
  have hxadd : W.addX u u ell = x := by
    have hb := b₂_eq_of_twoTorsion_factor W e₁ e₂ e₃ hfactor
    simp only [WeierstrassCurve.b₂] at hb
    simp only [WeierstrassCurve.Affine.addX]
    dsimp only [ell, s, u, t]
    field_simp [h2]
    linear_combination -hb + 4 * hr₁ + 4 * hr₂ + 4 * hr₃
  have hyadd : W.addY u u yq ell = y := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, hxadd]
    dsimp only [ell, yq, q, u, s, t, v]
    field_simp [h2]
    ring
  refine ⟨.some u yq hQ, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyq]
  rw [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨by rw [hslope, hxadd], by rw [hslope, hyadd]⟩

private lemma mwPoint_product (W : WeierstrassCurve.Affine F)
    (x y e₁ e₂ e₃ : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (hP : W.Nonsingular x y) (h2 : (2 : F) ≠ 0) :
    ((2 * y + W.a₁ * x + W.a₃) / 2) ^ 2 =
      (x - e₁) * (x - e₂) * (x - e₃) := by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have hc := completeSquare W x y
  rw [hP.1, mul_zero, sub_eq_zero] at hc
  have hp : W.twoTorsionPolynomial.toPoly.eval x =
      4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
    rw [hfactor]
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    ring
  rw [hp] at hc
  calc
    ((2 * y + W.a₁ * x + W.a₃) / 2) ^ 2 =
        (2 * y + W.a₁ * x + W.a₃) ^ 2 / 4 := by
      field_simp [h2, h4]
      ring
    _ = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) / 4 := by rw [hc]
    _ = (x - e₁) * (x - e₂) * (x - e₃) := by
      field_simp [h4]

private lemma mwSquare_right_of_mul (a b r p : F) (hr : r ^ 2 = a) (hr0 : r ≠ 0)
    (hp : p ^ 2 = a * b) : (p / r) ^ 2 = b := by
  field_simp [hr0]
  linear_combination hp - b * hr

private lemma mwSquare_third_of_product (a b c r s v : F)
    (hr : r ^ 2 = a) (hs : s ^ 2 = b) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hv : v ^ 2 = a * b * c) : (v / (r * s)) ^ 2 = c := by
  field_simp [hr0, hs0]
  linear_combination hv - b * c * hr - r ^ 2 * c * hs

private noncomputable def deltaPairHom [DecidableEq F] (W : WeierstrassCurve.Affine F)
    (e₁ e₂ e₃ : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : F) ≠ 0) :
    W.Point →+ Additive (SquareClass F) × Additive (SquareClass F) :=
  (deltaHom W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h2).prod
    (deltaHom W e₂ e₁ e₃ (hfactor.trans (by ring)) h₁₂.symm h₂₃ h2)

private lemma mwDeltaPair_ker_le_double [DecidableEq F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (e₁ e₂ e₃ : F)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : F) ≠ 0) :
    (deltaPairHom W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2).ker ≤
      (nsmulAddMonoidHom 2 : W.Point →+ W.Point).range := by
  intro P hPker
  have hker : deltaPairHom W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P = 0 := hPker
  have hδ₁ := congrArg Prod.fst hker
  have hδ₂ := congrArg Prod.snd hker
  change delta W e₁ e₂ e₃ h₁₂ h₁₃ P = 1 at hδ₁
  change delta W e₂ e₁ e₃ h₁₂.symm h₂₃ P = 1 at hδ₂
  cases P with
  | zero =>
      exact ⟨0, rfl⟩
  | some x y hP =>
      by_cases hx₁ : x = e₁
      · have hδ₁' : squareClass ((e₁ - e₂) * (e₁ - e₃))
            (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₁₃)) = 1 := by
          simpa only [delta_some_of_eq W e₁ e₂ e₃ x y h₁₂ h₁₃ hP hx₁] using hδ₁
        have hx₂ : x ≠ e₂ := fun h => h₁₂ (hx₁.symm.trans h)
        have hδ₂' : squareClass (x - e₂) (sub_ne_zero.mpr hx₂) = 1 := by
          simpa only [delta_some_of_ne W e₂ e₁ e₃ x y h₁₂.symm h₂₃ hP hx₂] using hδ₂
        rcases exists_sq_of_squareClass_eq_one _ _ hδ₁' with ⟨p, hp⟩
        rcases exists_sq_of_squareClass_eq_one _ _ hδ₂' with ⟨r₂, hr₂⟩
        have hr₂' : r₂ ^ 2 = e₁ - e₂ := by rw [← hr₂, hx₁]
        have hr₂0 : r₂ ≠ 0 := by
          intro hz
          rw [hz, zero_pow (by norm_num)] at hr₂'
          exact (sub_ne_zero.mpr h₁₂) hr₂'.symm
        let r₃ := p / r₂
        have hr₃ : r₃ ^ 2 = e₁ - e₃ := by
          exact mwSquare_right_of_mul (e₁ - e₂) (e₁ - e₃) r₂ p hr₂' hr₂0 hp.symm
        have hprod := mwPoint_product W x y e₁ e₂ e₃ hfactor hP h2
        have hv0 : (2 * y + W.a₁ * x + W.a₃) / 2 = 0 := by
          apply sq_eq_zero_iff.mp
          simpa [hx₁] using hprod
        rcases mwHalving_double W x y e₁ e₂ e₃ 0 r₂ r₃ hfactor h₁₂ h₁₃ h₂₃ h2 hP
            (by simp [hx₁]) (by simpa [hx₁] using hr₂') (by simpa [hx₁] using hr₃)
            (by simp [hv0]) with ⟨Q, hQ⟩
        refine ⟨Q, ?_⟩
        change 2 • Q = .some x y hP
        simpa only [two_smul] using hQ
      · by_cases hx₂ : x = e₂
        · have hδ₁' : squareClass (x - e₁) (sub_ne_zero.mpr hx₁) = 1 := by
            simpa only [delta_some_of_ne W e₁ e₂ e₃ x y h₁₂ h₁₃ hP hx₁] using hδ₁
          have hδ₂' : squareClass ((e₂ - e₁) * (e₂ - e₃))
              (mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) (sub_ne_zero.mpr h₂₃)) = 1 := by
            simpa only [delta_some_of_eq W e₂ e₁ e₃ x y h₁₂.symm h₂₃ hP hx₂] using hδ₂
          rcases exists_sq_of_squareClass_eq_one _ _ hδ₁' with ⟨r₁, hr₁⟩
          rcases exists_sq_of_squareClass_eq_one _ _ hδ₂' with ⟨p, hp⟩
          have hr₁' : r₁ ^ 2 = e₂ - e₁ := by rw [← hr₁, hx₂]
          have hr₁0 : r₁ ≠ 0 := by
            intro hz
            rw [hz, zero_pow (by norm_num)] at hr₁'
            exact (sub_ne_zero.mpr h₁₂.symm) hr₁'.symm
          let r₃ := p / r₁
          have hr₃ : r₃ ^ 2 = e₂ - e₃ := by
            exact mwSquare_right_of_mul (e₂ - e₁) (e₂ - e₃) r₁ p hr₁' hr₁0 hp.symm
          have hprod := mwPoint_product W x y e₁ e₂ e₃ hfactor hP h2
          have hv0 : (2 * y + W.a₁ * x + W.a₃) / 2 = 0 := by
            apply sq_eq_zero_iff.mp
            simpa [hx₂] using hprod
          rcases mwHalving_double W x y e₁ e₂ e₃ r₁ 0 r₃ hfactor h₁₂ h₁₃ h₂₃ h2 hP
              (by simpa [hx₂] using hr₁') (by simp [hx₂]) (by simpa [hx₂] using hr₃)
              (by simp [hv0]) with ⟨Q, hQ⟩
          refine ⟨Q, ?_⟩
          change 2 • Q = .some x y hP
          simpa only [two_smul] using hQ
        · by_cases hx₃ : x = e₃
          · have hδ₁' : squareClass (x - e₁) (sub_ne_zero.mpr hx₁) = 1 := by
              simpa only [delta_some_of_ne W e₁ e₂ e₃ x y h₁₂ h₁₃ hP hx₁] using hδ₁
            have hδ₂' : squareClass (x - e₂) (sub_ne_zero.mpr hx₂) = 1 := by
              simpa only [delta_some_of_ne W e₂ e₁ e₃ x y h₁₂.symm h₂₃ hP hx₂] using hδ₂
            rcases exists_sq_of_squareClass_eq_one _ _ hδ₁' with ⟨r₁, hr₁⟩
            rcases exists_sq_of_squareClass_eq_one _ _ hδ₂' with ⟨r₂, hr₂⟩
            have hprod := mwPoint_product W x y e₁ e₂ e₃ hfactor hP h2
            have hv0 : (2 * y + W.a₁ * x + W.a₃) / 2 = 0 := by
              apply sq_eq_zero_iff.mp
              simpa [hx₃] using hprod
            rcases mwHalving_double W x y e₁ e₂ e₃ r₁ r₂ 0 hfactor h₁₂ h₁₃ h₂₃ h2 hP
                hr₁.symm hr₂.symm (by simp [hx₃]) (by simp [hv0]) with ⟨Q, hQ⟩
            refine ⟨Q, ?_⟩
            change 2 • Q = .some x y hP
            simpa only [two_smul] using hQ
          · have hδ₁' : squareClass (x - e₁) (sub_ne_zero.mpr hx₁) = 1 := by
              simpa only [delta_some_of_ne W e₁ e₂ e₃ x y h₁₂ h₁₃ hP hx₁] using hδ₁
            have hδ₂' : squareClass (x - e₂) (sub_ne_zero.mpr hx₂) = 1 := by
              simpa only [delta_some_of_ne W e₂ e₁ e₃ x y h₁₂.symm h₂₃ hP hx₂] using hδ₂
            rcases exists_sq_of_squareClass_eq_one _ _ hδ₁' with ⟨r₁, hr₁⟩
            rcases exists_sq_of_squareClass_eq_one _ _ hδ₂' with ⟨r₂, hr₂⟩
            have hr₁0 : r₁ ≠ 0 := by
              intro hz
              rw [hz, zero_pow (by norm_num)] at hr₁
              exact (sub_ne_zero.mpr hx₁) hr₁
            have hr₂0 : r₂ ≠ 0 := by
              intro hz
              rw [hz, zero_pow (by norm_num)] at hr₂
              exact (sub_ne_zero.mpr hx₂) hr₂
            let v := (2 * y + W.a₁ * x + W.a₃) / 2
            let r₃ := v / (r₁ * r₂)
            have hprod := mwPoint_product W x y e₁ e₂ e₃ hfactor hP h2
            have hr₃ : r₃ ^ 2 = x - e₃ :=
              mwSquare_third_of_product (x - e₁) (x - e₂) (x - e₃) r₁ r₂ v
                hr₁.symm hr₂.symm hr₁0 hr₂0 hprod
            have hv : r₁ * r₂ * r₃ = v := by
              dsimp only [r₃]
              field_simp [hr₁0, hr₂0]
            rcases mwHalving_double W x y e₁ e₂ e₃ r₁ r₂ r₃ hfactor h₁₂ h₁₃ h₂₃ h2 hP
                hr₁.symm hr₂.symm hr₃ hv with ⟨Q, hQ⟩
            refine ⟨Q, ?_⟩
            change 2 • Q = .some x y hP
            simpa only [two_smul] using hQ

private noncomputable def mwOrd {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) : ℤ :=
  -Multiplicative.toAdd (v.valuationOfNeZero a)

private lemma mwOrd_eq_iff_valuation_eq {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    mwOrd v a = mwOrd v b ↔ v.valuation K (a : K) = v.valuation K (b : K) := by
  rw [← v.valuationOfNeZero_eq a, ← v.valuationOfNeZero_eq b, WithZero.coe_inj]
  constructor
  · intro h
    change -Multiplicative.toAdd (v.valuationOfNeZero a) =
      -Multiplicative.toAdd (v.valuationOfNeZero b) at h
    have ht : Multiplicative.toAdd (v.valuationOfNeZero a) =
        Multiplicative.toAdd (v.valuationOfNeZero b) := neg_injective h
    exact ht
  · intro h
    change -Multiplicative.toAdd (v.valuationOfNeZero a) =
      -Multiplicative.toAdd (v.valuationOfNeZero b)
    rw [h]

private lemma mwOrd_mul {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    mwOrd v (a * b) = mwOrd v a + mwOrd v b := by
  simp only [mwOrd, map_mul]
  rw [toAdd_mul]
  ring

private lemma mwOrd_pow {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) (n : ℕ) :
    mwOrd v (a ^ n) = (n : ℤ) * mwOrd v a := by
  induction n with
  | zero => simp [mwOrd]
  | succ n hn =>
      rw [pow_succ, mwOrd_mul, hn, Nat.cast_add, Nat.cast_one]
      ring

private lemma mwOrd_sub_eq_left {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0)
    (hlt : mwOrd v (Units.mk0 a ha) < mwOrd v (Units.mk0 b hb)) :
    mwOrd v (Units.mk0 (a - b) hab) = mwOrd v (Units.mk0 a ha) := by
  have hvunits : v.valuationOfNeZero (Units.mk0 b hb) <
      v.valuationOfNeZero (Units.mk0 a ha) := by
    rw [← Multiplicative.toAdd_lt]
    simpa only [mwOrd, neg_neg] using (neg_lt_neg hlt)
  have hvfield : v.valuation K b < v.valuation K a := by
    calc
      v.valuation K b = (v.valuationOfNeZero (Units.mk0 b hb) :
          WithZero (Multiplicative ℤ)) := by
        exact (v.valuationOfNeZero_eq (Units.mk0 b hb)).symm
      _ < (v.valuationOfNeZero (Units.mk0 a ha) :
          WithZero (Multiplicative ℤ)) := WithZero.coe_lt_coe.mpr hvunits
      _ = v.valuation K a := by
        exact v.valuationOfNeZero_eq (Units.mk0 a ha)
  apply (mwOrd_eq_iff_valuation_eq v _ _).2
  simpa only [Units.val_mk0] using
    (v.valuation K).map_sub_eq_of_lt_left hvfield

private lemma mwOrd_sub_eq_right {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0)
    (hlt : mwOrd v (Units.mk0 b hb) < mwOrd v (Units.mk0 a ha)) :
    mwOrd v (Units.mk0 (a - b) hab) = mwOrd v (Units.mk0 b hb) := by
  have hvunits : v.valuationOfNeZero (Units.mk0 a ha) <
      v.valuationOfNeZero (Units.mk0 b hb) := by
    rw [← Multiplicative.toAdd_lt]
    simpa only [mwOrd, neg_neg] using (neg_lt_neg hlt)
  have hvfield : v.valuation K a < v.valuation K b := by
    calc
      v.valuation K a = (v.valuationOfNeZero (Units.mk0 a ha) :
          WithZero (Multiplicative ℤ)) := by
        exact (v.valuationOfNeZero_eq (Units.mk0 a ha)).symm
      _ < (v.valuationOfNeZero (Units.mk0 b hb) :
          WithZero (Multiplicative ℤ)) := WithZero.coe_lt_coe.mpr hvunits
      _ = v.valuation K b := by
        exact v.valuationOfNeZero_eq (Units.mk0 b hb)
  apply (mwOrd_eq_iff_valuation_eq v _ _).2
  simpa only [Units.val_mk0] using
    (v.valuation K).map_sub_eq_of_lt_right hvfield

private lemma mwOrd_le_iff_valuation_le {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a b : Kˣ) :
    mwOrd v a ≤ mwOrd v b ↔ v.valuationOfNeZero b ≤ v.valuationOfNeZero a := by
  change -Multiplicative.toAdd (v.valuationOfNeZero a) ≤
      -Multiplicative.toAdd (v.valuationOfNeZero b) ↔ _
  rw [neg_le_neg_iff, ← Multiplicative.toAdd_le]

private lemma mwOrd_le_sub {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0)
    (hle : mwOrd v (Units.mk0 a ha) ≤ mwOrd v (Units.mk0 b hb)) :
    mwOrd v (Units.mk0 a ha) ≤ mwOrd v (Units.mk0 (a - b) hab) := by
  have hvunits : v.valuationOfNeZero (Units.mk0 b hb) ≤
      v.valuationOfNeZero (Units.mk0 a ha) :=
    (mwOrd_le_iff_valuation_le v _ _).mp hle
  have hvfield : v.valuation K b ≤ v.valuation K a := by
    calc
      v.valuation K b = (v.valuationOfNeZero (Units.mk0 b hb) :
          WithZero (Multiplicative ℤ)) := by
        exact (v.valuationOfNeZero_eq (Units.mk0 b hb)).symm
      _ ≤ (v.valuationOfNeZero (Units.mk0 a ha) :
          WithZero (Multiplicative ℤ)) := WithZero.coe_le_coe.mpr hvunits
      _ = v.valuation K a := by
        exact v.valuationOfNeZero_eq (Units.mk0 a ha)
  have hvsub : v.valuation K (a - b) ≤ v.valuation K a :=
    (v.valuation K).map_sub_le le_rfl hvfield
  apply (mwOrd_le_iff_valuation_le v _ _).mpr
  apply WithZero.coe_le_coe.mp
  calc
    (v.valuationOfNeZero (Units.mk0 (a - b) hab) :
        WithZero (Multiplicative ℤ)) = v.valuation K (a - b) := by
      exact v.valuationOfNeZero_eq (Units.mk0 (a - b) hab)
    _ ≤ v.valuation K a := hvsub
    _ = (v.valuationOfNeZero (Units.mk0 a ha) :
        WithZero (Multiplicative ℤ)) := by
      exact (v.valuationOfNeZero_eq (Units.mk0 a ha)).symm

private lemma mwOrd_neg {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a : K) (ha : a ≠ 0) :
    mwOrd v (Units.mk0 (-a) (neg_ne_zero.mpr ha)) = mwOrd v (Units.mk0 a ha) := by
  apply (mwOrd_eq_iff_valuation_eq v _ _).2
  simp

private lemma mwOrd_mk0_congr {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) :
    mwOrd v (Units.mk0 a ha) = mwOrd v (Units.mk0 b hb) := by
  congr 2

private lemma mwSubSub_ne {K : Type*} [Field K] (x a b : K) (hab : a ≠ b) :
    (x - a) - (x - b) ≠ 0 := by
  intro h
  apply hab
  have h' : x - a = x - b := sub_eq_zero.mp h
  calc
    a = x - (x - a) := by ring
    _ = x - (x - b) := by rw [h']
    _ = b := by ring

private lemma mwGoodPrime_even {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R)
    (x e₁ e₂ e₃ z : K)
    (hx₁ : x ≠ e₁) (hx₂ : x ≠ e₂) (hx₃ : x ≠ e₃)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (he₁ : ∀ he : e₁ ≠ 0, mwOrd v (Units.mk0 e₁ he) = 0)
    (he₂ : ∀ he : e₂ ≠ 0, mwOrd v (Units.mk0 e₂ he) = 0)
    (he₃ : ∀ he : e₃ ≠ 0, mwOrd v (Units.mk0 e₃ he) = 0)
    (h₁₂v : mwOrd v (Units.mk0 (e₁ - e₂) (sub_ne_zero.mpr h₁₂)) = 0)
    (h₁₃v : mwOrd v (Units.mk0 (e₁ - e₃) (sub_ne_zero.mpr h₁₃)) = 0)
    (h₂₃v : mwOrd v (Units.mk0 (e₂ - e₃) (sub_ne_zero.mpr h₂₃)) = 0)
    (hprod : z ^ 2 = (x - e₁) * (x - e₂) * (x - e₃)) :
    (2 : ℤ) ∣ mwOrd v (Units.mk0 (x - e₁) (sub_ne_zero.mpr hx₁)) ∧
      (2 : ℤ) ∣ mwOrd v (Units.mk0 (x - e₂) (sub_ne_zero.mpr hx₂)) ∧
      (2 : ℤ) ∣ mwOrd v (Units.mk0 (x - e₃) (sub_ne_zero.mpr hx₃)) := by
  let d₁ : Kˣ := Units.mk0 (x - e₁) (sub_ne_zero.mpr hx₁)
  let d₂ : Kˣ := Units.mk0 (x - e₂) (sub_ne_zero.mpr hx₂)
  let d₃ : Kˣ := Units.mk0 (x - e₃) (sub_ne_zero.mpr hx₃)
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num)] at hprod
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂))
      (sub_ne_zero.mpr hx₃)) hprod.symm
  have hunit : (Units.mk0 z hz) ^ 2 = d₁ * d₂ * d₃ := by
    apply Units.ext
    exact hprod
  have hord := congrArg (mwOrd v) hunit
  rw [mwOrd_pow, mwOrd_mul, mwOrd_mul] at hord
  norm_num at hord
  by_cases hx0 : x = 0
  · have hd₁ : mwOrd v d₁ = 0 := by
      dsimp only [d₁]
      by_cases he₁0 : e₁ = 0
      · exact (hx₁ (hx0.trans he₁0.symm)).elim
      · calc
          mwOrd v (Units.mk0 (x - e₁) (sub_ne_zero.mpr hx₁)) =
              mwOrd v (Units.mk0 (-e₁) (neg_ne_zero.mpr he₁0)) := by
            apply mwOrd_mk0_congr
            rw [hx0]
            ring
          _ = mwOrd v (Units.mk0 e₁ he₁0) := mwOrd_neg v e₁ he₁0
          _ = 0 := he₁ he₁0
    have hd₂ : mwOrd v d₂ = 0 := by
      dsimp only [d₂]
      by_cases he₂0 : e₂ = 0
      · exact (hx₂ (hx0.trans he₂0.symm)).elim
      · calc
          mwOrd v (Units.mk0 (x - e₂) (sub_ne_zero.mpr hx₂)) =
              mwOrd v (Units.mk0 (-e₂) (neg_ne_zero.mpr he₂0)) := by
            apply mwOrd_mk0_congr
            rw [hx0]
            ring
          _ = mwOrd v (Units.mk0 e₂ he₂0) := mwOrd_neg v e₂ he₂0
          _ = 0 := he₂ he₂0
    have hd₃ : mwOrd v d₃ = 0 := by
      dsimp only [d₃]
      by_cases he₃0 : e₃ = 0
      · exact (hx₃ (hx0.trans he₃0.symm)).elim
      · calc
          mwOrd v (Units.mk0 (x - e₃) (sub_ne_zero.mpr hx₃)) =
              mwOrd v (Units.mk0 (-e₃) (neg_ne_zero.mpr he₃0)) := by
            apply mwOrd_mk0_congr
            rw [hx0]
            ring
          _ = mwOrd v (Units.mk0 e₃ he₃0) := mwOrd_neg v e₃ he₃0
          _ = 0 := he₃ he₃0
    rw [hd₁, hd₂, hd₃]
    simp
  · let ux : Kˣ := Units.mk0 x hx0
    by_cases hneg : mwOrd v ux < 0
    · have hd₁ : mwOrd v d₁ = mwOrd v ux := by
        dsimp only [d₁, ux]
        by_cases he₁0 : e₁ = 0
        · subst e₁
          apply mwOrd_mk0_congr
          ring
        · exact mwOrd_sub_eq_left v x e₁ hx0 he₁0 (sub_ne_zero.mpr hx₁)
            (by simpa only [he₁ he₁0] using hneg)
      have hd₂ : mwOrd v d₂ = mwOrd v ux := by
        dsimp only [d₂, ux]
        by_cases he₂0 : e₂ = 0
        · subst e₂
          apply mwOrd_mk0_congr
          ring
        · exact mwOrd_sub_eq_left v x e₂ hx0 he₂0 (sub_ne_zero.mpr hx₂)
            (by simpa only [he₂ he₂0] using hneg)
      have hd₃ : mwOrd v d₃ = mwOrd v ux := by
        dsimp only [d₃, ux]
        by_cases he₃0 : e₃ = 0
        · subst e₃
          apply mwOrd_mk0_congr
          ring
        · exact mwOrd_sub_eq_left v x e₃ hx0 he₃0 (sub_ne_zero.mpr hx₃)
            (by simpa only [he₃ he₃0] using hneg)
      rw [hd₁, hd₂, hd₃] at hord ⊢
      constructor <;> omega
    · have hxnonneg : 0 ≤ mwOrd v ux := le_of_not_gt hneg
      change 0 ≤ mwOrd v (Units.mk0 x hx0) at hxnonneg
      have hd₁ : 0 ≤ mwOrd v d₁ := by
        dsimp only [d₁]
        by_cases he₁0 : e₁ = 0
        · subst e₁
          simpa only [sub_zero] using hxnonneg
        · by_cases hxord : mwOrd v (Units.mk0 x hx0) = 0
          · rw [← hxord]
            exact mwOrd_le_sub v x e₁ hx0 he₁0 (sub_ne_zero.mpr hx₁) (by
              rw [hxord, he₁ he₁0])
          · rw [mwOrd_sub_eq_right v x e₁ hx0 he₁0 (sub_ne_zero.mpr hx₁) (by
              rw [he₁ he₁0]; omega), he₁ he₁0]
      have hd₂ : 0 ≤ mwOrd v d₂ := by
        dsimp only [d₂]
        by_cases he₂0 : e₂ = 0
        · subst e₂
          simpa only [sub_zero] using hxnonneg
        · by_cases hxord : mwOrd v (Units.mk0 x hx0) = 0
          · rw [← hxord]
            exact mwOrd_le_sub v x e₂ hx0 he₂0 (sub_ne_zero.mpr hx₂) (by
              rw [hxord, he₂ he₂0])
          · rw [mwOrd_sub_eq_right v x e₂ hx0 he₂0 (sub_ne_zero.mpr hx₂) (by
              rw [he₂ he₂0]; omega), he₂ he₂0]
      have hd₃ : 0 ≤ mwOrd v d₃ := by
        dsimp only [d₃]
        by_cases he₃0 : e₃ = 0
        · subst e₃
          simpa only [sub_zero] using hxnonneg
        · by_cases hxord : mwOrd v (Units.mk0 x hx0) = 0
          · rw [← hxord]
            exact mwOrd_le_sub v x e₃ hx0 he₃0 (sub_ne_zero.mpr hx₃) (by
              rw [hxord, he₃ he₃0])
          · rw [mwOrd_sub_eq_right v x e₃ hx0 he₃0 (sub_ne_zero.mpr hx₃) (by
              rw [he₃ he₃0]; omega), he₃ he₃0]
      have hdiff₁₂ : mwOrd v (Units.mk0 ((x - e₁) - (x - e₂))
          (mwSubSub_ne x e₁ e₂ h₁₂)) = 0 := by
        calc
          _ = mwOrd v (Units.mk0 (-(e₁ - e₂)) (neg_ne_zero.mpr (sub_ne_zero.mpr h₁₂))) := by
            apply mwOrd_mk0_congr
            ring
          _ = mwOrd v (Units.mk0 (e₁ - e₂) (sub_ne_zero.mpr h₁₂)) :=
            mwOrd_neg v _ (sub_ne_zero.mpr h₁₂)
          _ = 0 := h₁₂v
      have hdiff₁₃ : mwOrd v (Units.mk0 ((x - e₁) - (x - e₃))
          (mwSubSub_ne x e₁ e₃ h₁₃)) = 0 := by
        calc
          _ = mwOrd v (Units.mk0 (-(e₁ - e₃)) (neg_ne_zero.mpr (sub_ne_zero.mpr h₁₃))) := by
            apply mwOrd_mk0_congr
            ring
          _ = mwOrd v (Units.mk0 (e₁ - e₃) (sub_ne_zero.mpr h₁₃)) :=
            mwOrd_neg v _ (sub_ne_zero.mpr h₁₃)
          _ = 0 := h₁₃v
      have hdiff₂₃ : mwOrd v (Units.mk0 ((x - e₂) - (x - e₃))
          (mwSubSub_ne x e₂ e₃ h₂₃)) = 0 := by
        calc
          _ = mwOrd v (Units.mk0 (-(e₂ - e₃)) (neg_ne_zero.mpr (sub_ne_zero.mpr h₂₃))) := by
            apply mwOrd_mk0_congr
            ring
          _ = mwOrd v (Units.mk0 (e₂ - e₃) (sub_ne_zero.mpr h₂₃)) :=
            mwOrd_neg v _ (sub_ne_zero.mpr h₂₃)
          _ = 0 := h₂₃v
      have hn₁₂ : ¬(0 < mwOrd v d₁ ∧ 0 < mwOrd v d₂) := by
        rintro ⟨hp₁, hp₂⟩
        rcases le_total (mwOrd v d₁) (mwOrd v d₂) with hle | hle
        · have := mwOrd_le_sub v (x - e₁) (x - e₂) (sub_ne_zero.mpr hx₁)
              (sub_ne_zero.mpr hx₂) (mwSubSub_ne x e₁ e₂ h₁₂) hle
          rw [hdiff₁₂] at this
          change mwOrd v d₁ ≤ 0 at this
          omega
        · have hs := mwOrd_le_sub v (x - e₂) (x - e₁) (sub_ne_zero.mpr hx₂)
              (sub_ne_zero.mpr hx₁) (mwSubSub_ne x e₂ e₁ h₁₂.symm) hle
          have hnegdiff : mwOrd v (Units.mk0 ((x - e₂) - (x - e₁))
              (mwSubSub_ne x e₂ e₁ h₁₂.symm)) = 0 := by
            calc
              _ = mwOrd v (Units.mk0 (-((x - e₁) - (x - e₂)))
                  (neg_ne_zero.mpr (mwSubSub_ne x e₁ e₂ h₁₂))) := by
                apply mwOrd_mk0_congr
                ring
              _ = _ := mwOrd_neg v _ (mwSubSub_ne x e₁ e₂ h₁₂)
              _ = 0 := hdiff₁₂
          rw [hnegdiff] at hs
          change mwOrd v d₂ ≤ 0 at hs
          omega
      have hn₁₃ : ¬(0 < mwOrd v d₁ ∧ 0 < mwOrd v d₃) := by
        rintro ⟨hp₁, hp₃⟩
        rcases le_total (mwOrd v d₁) (mwOrd v d₃) with hle | hle
        · have := mwOrd_le_sub v (x - e₁) (x - e₃) (sub_ne_zero.mpr hx₁)
              (sub_ne_zero.mpr hx₃) (mwSubSub_ne x e₁ e₃ h₁₃) hle
          rw [hdiff₁₃] at this
          change mwOrd v d₁ ≤ 0 at this
          omega
        · have hs := mwOrd_le_sub v (x - e₃) (x - e₁) (sub_ne_zero.mpr hx₃)
              (sub_ne_zero.mpr hx₁) (mwSubSub_ne x e₃ e₁ h₁₃.symm) hle
          have hnegdiff : mwOrd v (Units.mk0 ((x - e₃) - (x - e₁))
              (mwSubSub_ne x e₃ e₁ h₁₃.symm)) = 0 := by
            calc
              _ = mwOrd v (Units.mk0 (-((x - e₁) - (x - e₃)))
                  (neg_ne_zero.mpr (mwSubSub_ne x e₁ e₃ h₁₃))) := by
                apply mwOrd_mk0_congr
                ring
              _ = _ := mwOrd_neg v _ (mwSubSub_ne x e₁ e₃ h₁₃)
              _ = 0 := hdiff₁₃
          rw [hnegdiff] at hs
          change mwOrd v d₃ ≤ 0 at hs
          omega
      have hn₂₃ : ¬(0 < mwOrd v d₂ ∧ 0 < mwOrd v d₃) := by
        rintro ⟨hp₂, hp₃⟩
        rcases le_total (mwOrd v d₂) (mwOrd v d₃) with hle | hle
        · have := mwOrd_le_sub v (x - e₂) (x - e₃) (sub_ne_zero.mpr hx₂)
              (sub_ne_zero.mpr hx₃) (mwSubSub_ne x e₂ e₃ h₂₃) hle
          rw [hdiff₂₃] at this
          change mwOrd v d₂ ≤ 0 at this
          omega
        · have hs := mwOrd_le_sub v (x - e₃) (x - e₂) (sub_ne_zero.mpr hx₃)
              (sub_ne_zero.mpr hx₂) (mwSubSub_ne x e₃ e₂ h₂₃.symm) hle
          have hnegdiff : mwOrd v (Units.mk0 ((x - e₃) - (x - e₂))
              (mwSubSub_ne x e₃ e₂ h₂₃.symm)) = 0 := by
            calc
              _ = mwOrd v (Units.mk0 (-((x - e₂) - (x - e₃)))
                  (neg_ne_zero.mpr (mwSubSub_ne x e₂ e₃ h₂₃))) := by
                apply mwOrd_mk0_congr
                ring
              _ = _ := mwOrd_neg v _ (mwSubSub_ne x e₂ e₃ h₂₃)
              _ = 0 := hdiff₂₃
          rw [hnegdiff] at hs
          change mwOrd v d₃ ≤ 0 at hs
          omega
      constructor
      · by_cases hzero : mwOrd v d₁ = 0
        · rw [hzero]
          exact dvd_zero 2
        · have hd₂z : mwOrd v d₂ = 0 := by omega
          have hd₃z : mwOrd v d₃ = 0 := by omega
          refine ⟨mwOrd v (Units.mk0 z hz), ?_⟩
          rw [hd₂z, hd₃z, add_zero] at hord
          simpa only [add_zero, d₁] using hord.symm
      · constructor
        · by_cases hzero : mwOrd v d₂ = 0
          · rw [hzero]
            exact dvd_zero 2
          · have hd₁z : mwOrd v d₁ = 0 := by omega
            have hd₃z : mwOrd v d₃ = 0 := by omega
            refine ⟨mwOrd v (Units.mk0 z hz), ?_⟩
            rw [hd₁z, hd₃z, zero_add, add_zero] at hord
            exact hord.symm
        · by_cases hzero : mwOrd v d₃ = 0
          · rw [hzero]
            exact dvd_zero 2
          · have hd₁z : mwOrd v d₁ = 0 := by omega
            have hd₂z : mwOrd v d₂ = 0 := by omega
            refine ⟨mwOrd v (Units.mk0 z hz), ?_⟩
            rw [hd₁z, hd₂z, zero_add] at hord
            simpa only [zero_add, d₃] using hord.symm

private lemma mwValuationMod_two_eq_one_of_dvd {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ)
    (h : (2 : ℤ) ∣ mwOrd v a) :
    v.valuationOfNeZeroMod 2
      ((QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range) a) = 1 := by
  erw [IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod,
    MonoidHom.comp_apply, QuotientGroup.map_mk']
  change Multiplicative.ofAdd
    ((Multiplicative.toAdd (v.valuationOfNeZero a) : ℤ) : ZMod 2) = 1
  change ((Multiplicative.toAdd (v.valuationOfNeZero a) : ℤ) : ZMod 2) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  rcases h with ⟨c, hc⟩
  refine ⟨-c, ?_⟩
  calc
    Multiplicative.toAdd (v.valuationOfNeZero a) = -mwOrd v a := by simp [mwOrd]
    _ = (2 : ℤ) * -c := by rw [hc]; ring

private lemma mwOrd_eq_count {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (a : Kˣ) :
    mwOrd v a = FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton R⁰ (a : K)) := by
  let r := (IsLocalization.sec R⁰ (a : K)).1
  let d := (IsLocalization.sec R⁰ (a : K)).2
  have hd : algebraMap R K (d : R) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) d.property
  have hspan : FractionalIdeal.spanSingleton R⁰ (a : K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K (d : R))⁻¹ *
        (Ideal.span {r} : Ideal R) := by
    rw [FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul (FractionalIdeal.spanSingleton R⁰)]
    apply congr_arg
    rw [← IsLocalization.sec_spec R⁰ (a : K)]
    simp only [d]
    field_simp
  rw [FractionalIdeal.count_well_defined K v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr a.ne_zero) hspan]
  change -(-((Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {r} : Ideal R)).factors : ℤ) -
      -((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {(d : R)} : Ideal R)).factors : ℤ)) = _
  ring

private lemma mwBad_finite {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (a : Kˣ) :
    {v : IsDedekindDomain.HeightOneSpectrum R | mwOrd v a ≠ 0}.Finite := by
  rw [← Filter.eventually_cofinite]
  simpa only [mwOrd_eq_count] using
    FractionalIdeal.finite_factors (FractionalIdeal.spanSingleton R⁰ (a : K))

private noncomputable def mwBadOf {K : Type*} [Field K] [NumberField K] (a : K) :
    Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := by
  classical
  exact if ha : a = 0 then ∅ else {v | mwOrd v (Units.mk0 a ha) ≠ 0}

private lemma mwBadOf_finite {K : Type*} [Field K] [NumberField K] (a : K) :
    (mwBadOf a).Finite := by
  classical
  unfold mwBadOf
  split_ifs with ha
  · exact Set.finite_empty
  · exact mwBad_finite (Units.mk0 a ha)

private lemma mwOrd_eq_zero_of_not_mem_bad {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : K) (ha : a ≠ 0)
    (hv : v ∉ mwBadOf a) : mwOrd v (Units.mk0 a ha) = 0 := by
  classical
  change v ∉ (if h : a = 0 then ∅ else {w | mwOrd w (Units.mk0 a h) ≠ 0}) at hv
  rw [dite_eq_right ha] at hv
  exact not_ne_iff.mp hv

private noncomputable def mwDescentBad {K : Type*} [Field K] [NumberField K]
    (e₁ e₂ e₃ : K) : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  mwBadOf e₁ ∪ mwBadOf e₂ ∪ mwBadOf e₃ ∪
    mwBadOf (e₁ - e₂) ∪ mwBadOf (e₁ - e₃) ∪ mwBadOf (e₂ - e₃)

private lemma mwDescentBad_finite {K : Type*} [Field K] [NumberField K]
    (e₁ e₂ e₃ : K) : (mwDescentBad e₁ e₂ e₃).Finite := by
  exact (((((mwBadOf_finite e₁).union (mwBadOf_finite e₂)).union
    (mwBadOf_finite e₃)).union (mwBadOf_finite (e₁ - e₂))).union
    (mwBadOf_finite (e₁ - e₃))).union (mwBadOf_finite (e₂ - e₃))

private lemma mwDeltaOne_local {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (e₁ e₂ e₃ : K)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : K) ≠ 0) (P : W.Point)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hv : v ∉ mwDescentBad e₁ e₂ e₃) :
    v.valuationOfNeZeroMod 2 (delta W e₁ e₂ e₃ h₁₂ h₁₃ P) = 1 := by
  have hv' := hv
  simp only [mwDescentBad, Set.mem_union, not_or] at hv'
  have hv₁ : v ∉ mwBadOf e₁ := by aesop
  have hv₂ : v ∉ mwBadOf e₂ := by aesop
  have hv₃ : v ∉ mwBadOf e₃ := by aesop
  have hv₁₂ : v ∉ mwBadOf (e₁ - e₂) := by aesop
  have hv₁₃ : v ∉ mwBadOf (e₁ - e₃) := by aesop
  have hv₂₃ : v ∉ mwBadOf (e₂ - e₃) := by aesop
  have he₁ : ∀ he : e₁ ≠ 0, mwOrd v (Units.mk0 e₁ he) = 0 :=
    fun he => mwOrd_eq_zero_of_not_mem_bad v e₁ he hv₁
  have he₂ : ∀ he : e₂ ≠ 0, mwOrd v (Units.mk0 e₂ he) = 0 :=
    fun he => mwOrd_eq_zero_of_not_mem_bad v e₂ he hv₂
  have he₃ : ∀ he : e₃ ≠ 0, mwOrd v (Units.mk0 e₃ he) = 0 :=
    fun he => mwOrd_eq_zero_of_not_mem_bad v e₃ he hv₃
  have he₁₂ : mwOrd v (Units.mk0 (e₁ - e₂) (sub_ne_zero.mpr h₁₂)) = 0 :=
    mwOrd_eq_zero_of_not_mem_bad v _ _ hv₁₂
  have he₁₃ : mwOrd v (Units.mk0 (e₁ - e₃) (sub_ne_zero.mpr h₁₃)) = 0 :=
    mwOrd_eq_zero_of_not_mem_bad v _ _ hv₁₃
  have he₂₃ : mwOrd v (Units.mk0 (e₂ - e₃) (sub_ne_zero.mpr h₂₃)) = 0 :=
    mwOrd_eq_zero_of_not_mem_bad v _ _ hv₂₃
  cases P with
  | zero =>
      change v.valuationOfNeZeroMod 2 1 = 1
      exact map_one _
  | some x y hP =>
      by_cases hx₁ : x = e₁
      · rw [delta_some_of_eq W e₁ e₂ e₃ x y h₁₂ h₁₃ hP hx₁]
        apply mwValuationMod_two_eq_one_of_dvd
        refine ⟨0, ?_⟩
        calc
          mwOrd v (Units.mk0 ((e₁ - e₂) * (e₁ - e₃))
              (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₁₃))) =
              mwOrd v (Units.mk0 (e₁ - e₂) (sub_ne_zero.mpr h₁₂) *
                Units.mk0 (e₁ - e₃) (sub_ne_zero.mpr h₁₃)) := by
            apply congrArg (mwOrd v)
            apply Units.ext
            rfl
          _ = mwOrd v (Units.mk0 (e₁ - e₂) (sub_ne_zero.mpr h₁₂)) +
              mwOrd v (Units.mk0 (e₁ - e₃) (sub_ne_zero.mpr h₁₃)) := mwOrd_mul _ _ _
          _ = 2 * 0 := by rw [he₁₂, he₁₃]; norm_num
      · rw [delta_some_of_ne W e₁ e₂ e₃ x y h₁₂ h₁₃ hP hx₁]
        by_cases hx₂ : x = e₂
        · apply mwValuationMod_two_eq_one_of_dvd
          have hord : mwOrd v (Units.mk0 (x - e₁) (sub_ne_zero.mpr hx₁)) = 0 := by
            calc
              _ = mwOrd v (Units.mk0 (-(e₁ - e₂))
                  (neg_ne_zero.mpr (sub_ne_zero.mpr h₁₂))) := by
                apply mwOrd_mk0_congr
                rw [hx₂]
                ring
              _ = mwOrd v (Units.mk0 (e₁ - e₂) (sub_ne_zero.mpr h₁₂)) :=
                mwOrd_neg v _ (sub_ne_zero.mpr h₁₂)
              _ = 0 := he₁₂
          rw [hord]
          exact dvd_zero 2
        · by_cases hx₃ : x = e₃
          · apply mwValuationMod_two_eq_one_of_dvd
            have hord : mwOrd v (Units.mk0 (x - e₁) (sub_ne_zero.mpr hx₁)) = 0 := by
              calc
                _ = mwOrd v (Units.mk0 (-(e₁ - e₃))
                    (neg_ne_zero.mpr (sub_ne_zero.mpr h₁₃))) := by
                  apply mwOrd_mk0_congr
                  rw [hx₃]
                  ring
                _ = mwOrd v (Units.mk0 (e₁ - e₃) (sub_ne_zero.mpr h₁₃)) :=
                  mwOrd_neg v _ (sub_ne_zero.mpr h₁₃)
                _ = 0 := he₁₃
            rw [hord]
            exact dvd_zero 2
          · have hprod := mwPoint_product W x y e₁ e₂ e₃ hfactor hP h2
            have heven := mwGoodPrime_even v x e₁ e₂ e₃
              ((2 * y + W.a₁ * x + W.a₃) / 2) hx₁ hx₂ hx₃ h₁₂ h₁₃ h₂₃
              he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ hprod
            exact mwValuationMod_two_eq_one_of_dvd v _ heven.1

private noncomputable def mwDeltaOneSelmer
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (e₁ e₂ e₃ : K)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : K) ≠ 0) (P : W.Point) :
    @IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _ (mwDescentBad e₁ e₂ e₃) 2 :=
  ⟨delta W e₁ e₂ e₃ h₁₂ h₁₃ P,
    mwDeltaOne_local W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P⟩

private noncomputable def mwDeltaTwoSelmer
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (e₁ e₂ e₃ : K)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : K) ≠ 0) (P : W.Point) :
    @IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _ (mwDescentBad e₂ e₁ e₃) 2 :=
  mwDeltaOneSelmer W e₂ e₁ e₃ (hfactor.trans (by ring))
    h₁₂.symm h₂₃ h₁₃ h2 P

private noncomputable def mwSelmerPairHom
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (e₁ e₂ e₃ : K)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : K) ≠ 0) :
    W.Point →+
      Additive (@IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _
        (mwDescentBad e₁ e₂ e₃) 2) ×
      Additive (@IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _
        (mwDescentBad e₂ e₁ e₃) 2) where
  toFun P := (Additive.ofMul (mwDeltaOneSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P),
    Additive.ofMul (mwDeltaTwoSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P))
  map_zero' := by
    apply Prod.ext
    · change mwDeltaOneSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 0 = 1
      apply Subtype.ext
      exact delta_zero W e₁ e₂ e₃ h₁₂ h₁₃
    · change mwDeltaTwoSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 0 = 1
      apply Subtype.ext
      exact delta_zero W e₂ e₁ e₃ h₁₂.symm h₂₃
  map_add' P Q := by
    apply Prod.ext
    · change mwDeltaOneSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 (P + Q) =
        mwDeltaOneSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P *
          mwDeltaOneSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 Q
      apply Subtype.ext
      exact delta_add W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h2 P Q
    · change mwDeltaTwoSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 (P + Q) =
        mwDeltaTwoSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P *
          mwDeltaTwoSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 Q
      apply Subtype.ext
      exact delta_add W e₂ e₁ e₃ (hfactor.trans (by ring)) h₁₂.symm h₂₃ h2 P Q

private lemma mwSelmerPair_ker_le_double
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (e₁ e₂ e₃ : K)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : K) ≠ 0) :
    (mwSelmerPairHom W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2).ker ≤
      (nsmulAddMonoidHom 2 : W.Point →+ W.Point).range := by
  intro P hP
  apply mwDeltaPair_ker_le_double W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2
  have hk : mwSelmerPairHom W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P = 0 := hP
  have hk₁ := congrArg Prod.fst hk
  have hk₂ := congrArg Prod.snd hk
  change mwDeltaOneSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P = 1 at hk₁
  change mwDeltaTwoSelmer W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P = 1 at hk₂
  change deltaPairHom W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2 P = 0
  apply Prod.ext
  · change delta W e₁ e₂ e₃ h₁₂ h₁₃ P = 1
    exact congrArg Subtype.val hk₁
  · change delta W e₂ e₁ e₃ h₁₂.symm h₂₃ P = 1
    exact congrArg Subtype.val hk₂

private lemma mwSplit_two_range_finiteIndex
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (e₁ e₂ e₃ : K)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : K) ≠ 0)
    [Finite (@IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _
      (mwDescentBad e₁ e₂ e₃) 2)]
    [Finite (@IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _
      (mwDescentBad e₂ e₁ e₃) 2)] :
    (nsmulAddMonoidHom 2 : W.Point →+ W.Point).range.FiniteIndex := by
  let f := mwSelmerPairHom W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2
  let _ : Finite f.range := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : f.ker.FiniteIndex := inferInstance
  exact AddSubgroup.finiteIndex_of_le
    (mwSelmerPair_ker_le_double W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2)

private lemma mwSplit_finitelyGenerated
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (e₁ e₂ e₃ : K)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (h2 : (2 : K) ≠ 0)
    [Finite (@IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _
      (mwDescentBad e₁ e₂ e₃) 2)]
    [Finite (@IsDedekindDomain.selmerGroup (𝓞 K) _ _ K _ _ _
      (mwDescentBad e₂ e₁ e₃) 2)] : AddGroup.FG W.Point := by
  obtain ⟨C, hC⟩ := W.approx_parallelogram_law
  exact AddCommGroup.fg_of_descent'
    (mwSplit_two_range_finiteIndex W e₁ e₂ e₃ hfactor h₁₂ h₁₃ h₂₃ h2)
    (fun P => by
      rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight]
      exact Height.logHeight_nonneg _)
    hC

private lemma mwExists_three_roots {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine K) (h2 : (2 : K) ≠ 0)
    (hsplit : W.twoTorsionPolynomial.toPoly.Splits) :
    ∃ e₁ e₂ e₃ : K, W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃) := by
  rcases Polynomial.splits_iff_exists_multiset.mp hsplit with ⟨m, hm⟩
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have hdeg : W.twoTorsionPolynomial.toPoly.natDegree = 3 := by
    exact Cubic.natDegree_of_a_ne_zero h4
  have hlc : W.twoTorsionPolynomial.toPoly.leadingCoeff = 4 :=
    Cubic.leadingCoeff_of_a_ne_zero h4
  have hprod0 : (Multiset.map (fun x : K => X - C x) m).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    simp only [Multiset.mem_map, not_exists, not_and]
    intro p hp hpm
    exact Polynomial.X_sub_C_ne_zero p hpm
  have hproddeg : (Multiset.map (fun x : K => X - C x) m).prod.natDegree = m.card := by
    rw [Polynomial.natDegree_multiset_prod _ (by
      simp only [Multiset.mem_map, not_exists, not_and]
      intro p hp hpm
      exact Polynomial.X_sub_C_ne_zero p hpm)]
    simp only [Multiset.map_map, Function.comp_apply, Polynomial.natDegree_X_sub_C]
    simp
  have hcard : m.card = 3 := by
    have h := congrArg Polynomial.natDegree hm
    rw [hdeg] at h
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (hlc.symm ▸ h4)) hprod0,
      Polynomial.natDegree_C, hproddeg] at h
    omega
  rcases Multiset.card_eq_three.mp hcard with ⟨e₁, e₂, e₃, rfl⟩
  refine ⟨e₁, e₂, e₃, ?_⟩
  calc
    W.twoTorsionPolynomial.toPoly =
        C W.twoTorsionPolynomial.toPoly.leadingCoeff *
          (Multiset.map (fun x => X - C x) {e₁, e₂, e₃}).prod := hm
    _ = C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃) := by
      rw [hlc]
      simp
      ring

private lemma mwThree_roots_ne {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] (e₁ e₂ e₃ : K)
    (hfactor : W.twoTorsionPolynomial.toPoly =
      C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (h2 : (2 : K) ≠ 0) : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
  let Q : Cubic K :=
    ⟨4, 4 * -(e₁ + e₂ + e₃),
      4 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃), 4 * -(e₁ * e₂ * e₃)⟩
  have hcubic : W.twoTorsionPolynomial = Q := by
    apply (Cubic.toPoly_injective _ _).mp
    rw [hfactor]
    exact Cubic.C_mul_prod_X_sub_C_eq
  have hdisc := W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic
    (isUnit_iff_ne_zero.mpr h2)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hdisc
    rw [hcubic]
    simp [Q, Cubic.discr, h]
    ring
  · intro h
    apply hdisc
    rw [hcubic]
    simp [Q, Cubic.discr, h]
    ring
  · intro h
    apply hdisc
    rw [hcubic]
    simp [Q, Cubic.discr, h]
    ring

private lemma mwFG_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddGroup.FG H] (f : G →+ H) (hf : Function.Injective f) : AddGroup.FG G := by
  have htop : (⊤ : Submodule ℤ H).FG := by
    rw [Submodule.fg_iff_addSubgroup_fg]
    exact AddGroup.fg_def.mp inferInstance
  have hrange : f.toIntLinearMap.range.FG := htop.of_le le_top
  apply Module.Finite.iff_addGroup_fg.mp
  apply Module.Finite.of_fg_top
  rw [← Submodule.fg_map_iff f.toIntLinearMap hf]
  simpa only [Submodule.map_top] using hrange

private lemma mwFG_of_baseChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
    [AddGroup.FG (W.baseChange L).Point] : AddGroup.FG W.Point := by
  exact mwFG_of_injective
    (WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId K L))
    (WeierstrassCurve.Affine.Point.map_injective (W' := W) (Algebra.ofId K L))

private lemma mwTwoTorsion_baseChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve.Affine K) :
    (W.baseChange L).twoTorsionPolynomial.toPoly =
      W.twoTorsionPolynomial.toPoly.map (algebraMap K L) := by
  rw [← Cubic.map_toPoly]
  apply congrArg Cubic.toPoly
  apply Cubic.ext <;>
    simp [Cubic.map, WeierstrassCurve.twoTorsionPolynomial,
      WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      map_ofNat]

private lemma mwAffine_finitelyGenerated_of_selmer_finite
    {K : Type u} [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (hfinite : ∀ {F : Type u} [Field F] [NumberField F]
      (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))), S.Finite →
        Finite (@IsDedekindDomain.selmerGroup
          (NumberField.RingOfIntegers F) _ _ F _ _ _ S 2)) :
    AddGroup.FG W.Point := by
  classical
  let p := W.twoTorsionPolynomial.toPoly
  let L := Polynomial.SplittingField p
  let _ : FiniteDimensional K L :=
    Polynomial.IsSplittingField.finiteDimensional L p
  let _ : NumberField L := NumberField.of_module_finite K L
  let _ : (W.baseChange L).IsElliptic := by
    change (W.map (algebraMap K L)).IsElliptic
    infer_instance
  have hsplit : (W.baseChange L).twoTorsionPolynomial.toPoly.Splits := by
    rw [mwTwoTorsion_baseChange]
    exact Polynomial.SplittingField.splits p
  have h2 : (2 : L) ≠ 0 := by norm_num
  obtain ⟨e₁, e₂, e₃, hfactor⟩ :=
    mwExists_three_roots (W.baseChange L) h2 hsplit
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ :=
    mwThree_roots_ne (W.baseChange L) e₁ e₂ e₃ hfactor h2
  let _ : Finite (@IsDedekindDomain.selmerGroup
      (NumberField.RingOfIntegers L) _ _ L _ _ _
      (mwDescentBad e₁ e₂ e₃) 2) :=
    hfinite (mwDescentBad e₁ e₂ e₃) (mwDescentBad_finite e₁ e₂ e₃)
  let _ : Finite (@IsDedekindDomain.selmerGroup
      (NumberField.RingOfIntegers L) _ _ L _ _ _
      (mwDescentBad e₂ e₁ e₃) 2) :=
    hfinite (mwDescentBad e₂ e₁ e₃) (mwDescentBad_finite e₂ e₁ e₃)
  let _ : AddGroup.FG (W.baseChange L).Point :=
    mwSplit_finitelyGenerated (W.baseChange L) e₁ e₂ e₃
      hfactor h₁₂ h₁₃ h₂₃ h2
  exact mwFG_of_baseChange (L := L) W


/--
If `K` is a number field and `W : WeierstrassCurve K` is elliptic, then the abelian group
`WeierstrassCurve.Projective.Point W` is finitely generated. Source: L. J. Mordell, Proc. Camb.
Phil. Soc. 21 (1922) and A. Weil, L'arithmétique sur les courbes algébriques, Acta Math. 52
(1929), 281–315, DOI 10.1007/BF02592688; Silverman, AEC; Lean states elliptic-curve
specialization via `WeierstrassCurve` while general theorem is for abelian varieties over number
fields.

Proves `Wanted` entry `mordellWeil`.

Proof: Complete 2-descent over the splitting field of the 2-torsion cubic, followed by Mathlib's
height descent lemma; see Silverman, AEC, Ch. VIII.
-/
public theorem mordellWeil {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    AddGroup.FG (WeierstrassCurve.Projective.Point W) := by
  classical
  let _ : AddGroup.FG W.toAffine.Point :=
    mwAffine_finitelyGenerated_of_selmer_finite W.toAffine fun S hS ↦
      MathlibExt.RingTheory.DedekindDomain.SelmerGroup.finite_selmerGroup S hS 2 (by norm_num)
  exact mwFG_of_injective
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv W).toAddMonoidHom
    (WeierstrassCurve.Projective.Point.toAffineAddEquiv W).injective

end MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilWanted
