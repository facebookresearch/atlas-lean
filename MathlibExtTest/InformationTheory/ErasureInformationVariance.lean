/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasureInformationVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open scoped BigOperators ENNReal
open InformationTheory

example (ε : ℝ≥0∞) (hε : ε ≤ 1) :
    let p := PMF.uniformFintype Bool
    let W := erasureChannel (α := Bool) ε hε
    let Q := p.bind W
    let i := fun x y => Real.log (((W x) y).toReal / (Q y).toReal)
    let I := ∑ x, (p x).toReal * ∑ y, ((W x) y).toReal * i x y
    (∑ x, (p x).toReal * ∑ y, ((W x) y).toReal * (i x y - I)^2) =
      ε.toReal * (1 - ε.toReal) * (Real.log 2)^2 := by
  let p := PMF.uniformFintype Bool
  have hw (x : Bool) : (p x).toReal = (2 : ℝ)⁻¹ := by
    norm_num [p, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hL (x : Bool) : selfInformationNatsZeroExtension p x = Real.log 2 := by
    simp [selfInformationNatsZeroExtension, hw, Real.log_inv]
  have hH : shannonEntropyNats p = Real.log 2 := by
    rw [shannonEntropyNats_eq_sum_mul_selfInformation, Fintype.sum_bool]
    simp only [hw, hL]
    ring
  have h := erasure_information_variance p ε hε
  refine h.2.2.2.trans ?_
  rw [h.2.2.1]
  simp only [hL, hH, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_bool, hw]
  ring


/-- The input law `(1/4, 3/4, 0)` on three symbols; the last symbol is off the support. -/
private noncomputable def skewLaw : PMF (Fin 3) :=
  PMF.ofFintype ![1 / 4, 3 / 4, 0] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero]
    rw [ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num))

private theorem skewLaw_toReal :
    (skewLaw 0).toReal = 1 / 4 ∧ (skewLaw 1).toReal = 3 / 4 ∧ (skewLaw 2).toReal = 0 := by
  simp [skewLaw, PMF.ofFintype_apply, ENNReal.toReal_div]

private theorem skewLaw_sums :
    let L := selfInformationNatsZeroExtension skewLaw
    let H := shannonEntropyNats skewLaw
    L 2 = 0 ∧
    ∑ x, (skewLaw x).toReal * (L x)^2 =
      (2 * Real.log 2)^2 / 4 + 3 / 4 * (2 * Real.log 2 - Real.log 3)^2 ∧
    ∑ x, (skewLaw x).toReal * (L x - H)^2 = 3 / 16 * (Real.log 3)^2 := by
  obtain ⟨h0, h1, h2⟩ := skewLaw_toReal
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have L0 : selfInformationNatsZeroExtension skewLaw 0 = 2 * Real.log 2 := by
    rw [selfInformationNatsZeroExtension, ite_eq_right (by rw [h0]; norm_num), h0,
      one_div, Real.log_inv, neg_neg, hl4]
  have L1 : selfInformationNatsZeroExtension skewLaw 1 = 2 * Real.log 2 - Real.log 3 := by
    rw [selfInformationNatsZeroExtension, ite_eq_right (by rw [h1]; norm_num), h1,
      Real.log_div (by norm_num) (by norm_num), hl4]
    ring
  have L2 : selfInformationNatsZeroExtension skewLaw 2 = 0 := by
    rw [selfInformationNatsZeroExtension, ite_eq_left h2]
  have hH : shannonEntropyNats skewLaw = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
    rw [shannonEntropyNats_eq_sum_mul_selfInformation, Fin.sum_univ_three, h0, h1, h2,
      L0, L1, L2]
    ring
  refine ⟨L2, ?_, ?_⟩
  · rw [Fin.sum_univ_three, h0, h1, h2, L0, L1, L2]; ring
  · rw [Fin.sum_univ_three, hH, h0, h1, h2, L0, L1, L2]; ring

/-- At `e = 1/2`: the off-support row has zero mean and variance, and the joint variance exceeds
the average row variance by `(3/64)(log 3)²`. -/
example :
    let ε := ENNReal.ofReal (1 / 2)
    let W := erasureChannel (α := Fin 3) ε (by norm_num [ε])
    let Q := skewLaw.bind W
    let i := fun x y => Real.log (((W x) y).toReal / (Q y).toReal)
    let m := fun x => ∑ y, ((W x) y).toReal * i x y
    let I := ∑ x, (skewLaw x).toReal * m x
    let v := fun x => ∑ y, ((W x) y).toReal * (i x y - m x)^2
    let Vrow := ∑ x, (skewLaw x).toReal * v x
    let V := ∑ x, (skewLaw x).toReal * ∑ y, ((W x) y).toReal * (i x y - I)^2
    m 2 = 0 ∧ v 2 = 0 ∧ V - Vrow = 3 / 64 * (Real.log 3)^2 := by
  have hε : (ENNReal.ofReal (1 / 2)).toReal = 1 / 2 := by norm_num
  have h := erasure_information_variance skewLaw (ENNReal.ofReal (1 / 2)) (by norm_num)
  obtain ⟨hL2, -, hgap⟩ := skewLaw_sums
  refine ⟨?_, ?_, ?_⟩
  · rw [(h.1 2).1, hL2, mul_zero]
  · rw [(h.1 2).2, hL2]; ring
  · rw [h.2.2.2, hgap, hε]; ring

/-- At `e = 0`: the average row variance vanishes but the joint variance is `(3/16)(log 3)²`. -/
example :
    let ε : ℝ≥0∞ := 0
    let W := erasureChannel (α := Fin 3) ε (by norm_num [ε])
    let Q := skewLaw.bind W
    let i := fun x y => Real.log (((W x) y).toReal / (Q y).toReal)
    let m := fun x => ∑ y, ((W x) y).toReal * i x y
    let I := ∑ x, (skewLaw x).toReal * m x
    let v := fun x => ∑ y, ((W x) y).toReal * (i x y - m x)^2
    let Vrow := ∑ x, (skewLaw x).toReal * v x
    let V := ∑ x, (skewLaw x).toReal * ∑ y, ((W x) y).toReal * (i x y - I)^2
    Vrow = 0 ∧ V = 3 / 16 * (Real.log 3)^2 := by
  have h := erasure_information_variance skewLaw (0 : ℝ≥0∞) (by norm_num)
  obtain ⟨-, -, hgap⟩ := skewLaw_sums
  refine ⟨?_, ?_⟩
  · rw [h.2.2.1]; simp
  · rw [h.2.2.2, h.2.2.1, hgap]; simp

/-- At `e = 1`: both the average row variance and the joint variance vanish. -/
example :
    let ε : ℝ≥0∞ := 1
    let W := erasureChannel (α := Fin 3) ε (by norm_num [ε])
    let Q := skewLaw.bind W
    let i := fun x y => Real.log (((W x) y).toReal / (Q y).toReal)
    let m := fun x => ∑ y, ((W x) y).toReal * i x y
    let I := ∑ x, (skewLaw x).toReal * m x
    let v := fun x => ∑ y, ((W x) y).toReal * (i x y - m x)^2
    let Vrow := ∑ x, (skewLaw x).toReal * v x
    let V := ∑ x, (skewLaw x).toReal * ∑ y, ((W x) y).toReal * (i x y - I)^2
    Vrow = 0 ∧ V = 0 := by
  have h := erasure_information_variance skewLaw (1 : ℝ≥0∞) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h.2.2.1]; simp
  · rw [h.2.2.2, h.2.2.1]; simp
