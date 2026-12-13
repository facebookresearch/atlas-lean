/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.CircleInterlacingResidues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating cube roots and a nonalternating configuration

The cube roots of $1$ and $-1$ alternate and have normalized weights $1/3$. Placing two
angles in the first gap destroys interlacing and produces two ratios of opposite signs.
-/

open Finset Real Complex

namespace CircleInterlacing.Examples

private noncomputable abbrev halfSin (x y : ℝ) := Real.sin ((x - y) / 2)

private noncomputable abbrev ratio {n : ℕ} (x y : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :=
  (∏ l, halfSin (x j) (y l)) / ∏ l ∈ univ.erase j, halfSin (x j) (x l)

private noncomputable abbrev point (t : ℝ) := Complex.exp ((t : ℂ) * I)

private lemma ep (s t : ℝ) : point (s + t) = point s * point t := by
  simp [point, add_mul, Complex.exp_add]

private abbrev Three := Fin 3

private noncomputable def x : Three → ℝ := ![0, 2 * π / 3, 4 * π / 3]

private noncomputable def y : Three → ℝ := ![π / 3, π, 5 * π / 3]

private noncomputable def bad : Three → ℝ := ![π / 6, π / 3, π]

private lemma monoX : StrictMono x := by
  apply Fin.strictMono_iff_lt_succ.mpr; intro i
  fin_cases i <;> dsimp [x] <;> linarith [Real.pi_pos]

private lemma monoY : StrictMono y := by
  apply Fin.strictMono_iff_lt_succ.mpr; intro i
  fin_cases i <;> dsimp [y] <;> linarith [Real.pi_pos]

private lemma monoB : StrictMono bad := by
  apply Fin.strictMono_iff_lt_succ.mpr; intro i
  fin_cases i <;> dsimp [bad] <;> linarith [Real.pi_pos]

private lemma ix (j : Three) : x j ∈ Set.Ico 0 (2 * π) := by
  fin_cases j <;> constructor <;> dsimp [x] <;> linarith [Real.pi_pos]

private lemma iy (j : Three) : y j ∈ Set.Ico 0 (2 * π) := by
  fin_cases j <;> constructor <;> dsimp [y] <;> linarith [Real.pi_pos]

private lemma ib (j : Three) : bad j ∈ Set.Ico 0 (2 * π) := by
  fin_cases j <;> constructor <;> dsimp [bad] <;> linarith [Real.pi_pos]

private lemma dis (j l : Three) : x j ≠ y l := by
  fin_cases j <;> fin_cases l <;> dsimp [x, y] <;> linarith [Real.pi_pos]

private lemma disB (j l : Three) : x j ≠ bad l := by
  fin_cases j <;> fin_cases l <;> dsimp [x, bad] <;> linarith [Real.pi_pos]

private lemma alt : ∀ j l : Three, y l < x j ↔ l < j := by
  intro j l; fin_cases j <;> fin_cases l <;> norm_num [x, y] <;> linarith [Real.pi_pos]

private lemma cubes (j : Three) : point (x j) ^ 3 = 1 ∧ point (y j) ^ 3=-1 := by
  have cube (t : ℝ) : point t ^ 3 = point (3 * t) := by
    rw [pow_succ, sq, ← ep, ← ep]; congr 1; ring
  have e1 : point π  = -1 := Complex.exp_pi_mul_I
  have e2 : point (2 * π) = 1 := by
    rw [two_mul, ep, e1]; norm_num
  have e3 : point (3 * π)  = -1 := by
    rw [show 3 * π = 2 * π + π by ring, ep, e2, e1]; norm_num
  have e4 : point (4 * π) = 1 := by
    rw [show 4 * π = 2 * π + 2 * π by ring, ep, e2]; norm_num
  have e5 : point (5 * π)  = -1 := by
    rw [show 5 * π = 4 * π + π by ring, ep, e4, e1]; norm_num
  rw [cube, cube]; fin_cases j
  · change point (3 * 0) = 1 ∧ point (3 * (π / 3))  = -1
    rw [show 3 * (π / 3) = π by ring]; exact ⟨by simp [point], e1⟩
  · change point (3 * (2 * π / 3)) = 1 ∧ point (3 * π)  = -1
    rw [show 3 * (2 * π / 3) = 2 * π by ring]; exact ⟨e2, e3⟩
  · change point (3 * (4 * π / 3)) = 1 ∧ point (3 * (5 * π / 3))  = -1
    rw [show 3 * (4 * π / 3) = 4 * π by ring, show 3 * (5 * π / 3) = 5 * π by ring]; exact ⟨e4, e5⟩

private lemma vals (j : Three) : ratio x y j = -1 / 3 := by
  have e0 : (univ : Finset Three).erase 0 = {1, 2} := by decide
  have e1 : (univ : Finset Three).erase 1 = {0, 2} := by decide
  have e2 : (univ : Finset Three).erase 2 = {0, 1} := by decide
  have sn1 : Real.sin (π / 6) = 1 / 2 := Real.sin_pi_div_six
  have sn2 : Real.sin (π / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have sn4 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, sn2]
  have sn5 : Real.sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, sn1]
  have e : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have sn3 := Real.sin_pi_div_two
  have v1n : Real.sin (π * (-1 / 6))  = -(1 / 2) := by
    rw [show π * (-1 / 6)  = -(π / 6) by ring, Real.sin_neg]; exact congrArg Neg.neg sn1
  have v2n : Real.sin (π * (-1 / 3))  = -(Real.sqrt 3 / 2) := by
    rw [show π * (-1 / 3)  = -(π / 3) by ring, Real.sin_neg]; exact congrArg Neg.neg sn2
  have v3n : Real.sin (π * (-1 / 2))  = -(1) := by
    rw [show π * (-1 / 2)  = -(π / 2) by ring, Real.sin_neg]; exact congrArg Neg.neg sn3
  have v4p : Real.sin (π * (2 / 3)) = Real.sqrt 3 / 2 := by
    rw [show π * (2 / 3) = (2 * π / 3) by ring]; exact sn4
  have v4n : Real.sin (π * (-2 / 3))  = -(Real.sqrt 3 / 2) := by
    rw [show π * (-2 / 3)  = -(2 * π / 3) by ring, Real.sin_neg]; exact congrArg Neg.neg sn4
  have v5n : Real.sin (π * (-5 / 6))  = -(1 / 2) := by
    rw [show π * (-5 / 6)  = -(5 * π / 6) by ring, Real.sin_neg]; exact congrArg Neg.neg sn5
  fin_cases j <;> simp [ratio, halfSin, e0, e1, e2, x, y, Fin.prod_univ_succ] <;>
    ring_nf <;> simp only [v1n, v2n, v3n, v4p, v4n, v5n] <;>
    field_simp <;> (try simp only [sn1, sn2, sn3]) <;> nlinarith

example : (∀ j : Three, point (x j) ^ 3 = 1 ∧ point (y j) ^ 3  = -1) ∧
    (∀ j, 0 < ratio x y j / ∑ i, ratio x y i) ∧
    (∀ j, ratio x y j / (∑ i, ratio x y i) = 1 / 3) ∧
    (∑ j, ratio x y j / (∑ i, ratio x y i)) = 1 := by
  have h := sine_ratio_criterion_and_residues x y monoX monoY ix iy dis
  have mass := h.2.2.2.2.2 (Or.inl alt)
  refine ⟨cubes, mass.1, ?_, mass.2⟩
  intro j; simp_rw [vals]; norm_num


private lemma bad_signs : ratio x bad 0 < 0 ∧ 0 < ratio x bad 1 := by
  have pos {a b : ℝ} (hp : 0 < (a - b) / 2) (hq : (a - b) / 2 < π) : 0 < halfSin a b :=
    Real.sin_pos_of_pos_of_lt_pi hp hq
  have neg {a b : ℝ} (hp : 0 < (b - a) / 2) (hq : (b - a) / 2 < π) : halfSin a b < 0 := by
    have e := pos hp hq
    dsimp only [halfSin] at e ⊢; rw [show (b - a) / 2  = -((a - b) / 2) by ring, Real.sin_neg] at e
    linarith
  have e0 : (univ : Finset Three).erase 0 = {1, 2} := by decide
  have e1 : (univ : Finset Three).erase 1 = {0, 2} := by decide
  have s₀ (l : Three) : halfSin (x 0) (bad l) < 0 := by
    fin_cases l <;> apply neg <;> dsimp [x, bad] <;> linarith [Real.pi_pos]
  have d₀ (l : Three) (hl : l ≠ 0) : halfSin (x 0) (x l) < 0 := by
    fin_cases l <;> first | contradiction | (apply neg <;> dsimp [x] <;> linarith [Real.pi_pos])
  have s₁ (l : Three) (hl : l ≠ 2) : 0 < halfSin (x 1) (bad l) := by
    fin_cases l <;> first | contradiction |
      (apply pos <;> dsimp [x, bad] <;> linarith [Real.pi_pos])
  have s₂ : halfSin (x 1) (bad 2) < 0 := by
    apply neg <;> dsimp [x, bad] <;> linarith [Real.pi_pos]
  have d₁ : 0 < halfSin (x 1) (x 0) := by
    apply pos <;> dsimp [x] <;> linarith [Real.pi_pos]
  have d₂ : halfSin (x 1) (x 2) < 0 := by
    apply neg <;> dsimp [x] <;> linarith [Real.pi_pos]
  have expand (v : Three → ℝ) : (∏ j, v j) = v 0 * (v 1 * v 2) := by simp [Fin.prod_univ_succ]
  constructor
  · rw [ratio, expand, e0]; norm_num only [Finset.prod_insert, Finset.prod_singleton, Fin.isValue,
      Fin.reduceEq, Finset.mem_singleton, not_false_eq_true]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (s₀ 0) (mul_pos_of_neg_of_neg (s₀ 1) (s₀ 2)))
      (mul_pos_of_neg_of_neg (d₀ 1 (by decide)) (d₀ 2 (by decide)))
  · rw [ratio, expand, e1]; norm_num only [Finset.prod_insert, Finset.prod_singleton, Fin.isValue,
      Fin.reduceEq, Finset.mem_singleton, not_false_eq_true]
    exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (s₁ 0 (by decide)) (mul_neg_of_pos_of_neg (s₁ 1 (by decide)) s₂))
      (mul_neg_of_pos_of_neg d₁ d₂)

private def badAlt :=
  (∀ j l : Three, bad l < x j ↔ l < j) ∨ (∀ j l : Three, bad l < x j ↔ l ≤ j)

private lemma not_alternating : ¬badAlt := by
  have h := sine_ratio_criterion_and_residues x bad monoX monoB ix ib disB
  intro hc
  rcases h.1.mp hc with hp | hn
  · exact (not_lt_of_gt bad_signs.1) (hp 0)
  · exact (not_lt_of_gt bad_signs.2) (hn 1)

end CircleInterlacing.Examples
