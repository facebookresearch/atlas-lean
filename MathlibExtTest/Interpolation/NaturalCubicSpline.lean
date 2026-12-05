/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

import MathlibExt.Interpolation.NaturalCubicSpline

/-! # Natural cubic spline tests -/

open MathlibExt.Interpolation Polynomial

private noncomputable def leftPiece : ℝ[X] := C (5 / 2) * X - C (1 / 2) * X ^ 3
private noncomputable def rightPiece : ℝ[X] :=
  C (1 / 2) * X ^ 3 - C 3 * X ^ 2 + C (11 / 2) * X - 1

private lemma leftDegree : leftPiece.natDegree ≤ 3 := by
  simpa only [leftPiece, pow_one, max_eq_right (by decide : (1 : ℕ) ≤ 3)] using
    natDegree_sub_le_of_le
      (natDegree_C_mul_X_pow_le (5 / 2 : ℝ) 1) (natDegree_C_mul_X_pow_le (1 / 2 : ℝ) 3)

private lemma rightDegree : rightPiece.natDegree ≤ 3 := by
  simpa only [rightPiece, pow_one, max_eq_left (by decide : (2 : ℕ) ≤ 3),
    max_eq_left (by decide : (1 : ℕ) ≤ 3), max_eq_left (by decide : (0 : ℕ) ≤ 3)] using
    natDegree_sub_le_of_le
      (natDegree_add_le_of_le
        (natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le (1 / 2 : ℝ) 3)
          (natDegree_C_mul_X_pow_le (3 : ℝ) 2))
        (natDegree_C_mul_X_pow_le (11 / 2 : ℝ) 1))
      (show (1 : ℝ[X]).natDegree ≤ 0 by simp)

-- Affinely tilted two-piece spline: the joining jet is (2, 1, -3), not a zero jet.
private lemma leftValues : leftPiece.eval 0 = 0 ∧ leftPiece.eval 1 = 2 := by
  norm_num [leftPiece]

private lemma rightValues : rightPiece.eval 1 = 2 ∧ rightPiece.eval 2 = 2 := by
  norm_num [rightPiece]

private lemma leftDerivatives : leftPiece.derivative.eval 1 = 1 ∧
    leftPiece.derivative.derivative.eval 1 = -3 ∧ leftPiece.derivative.derivative.eval 0 = 0 := by
  norm_num [leftPiece, derivative_sub, derivative_C_mul_X, derivative_C_mul_X_pow]

private lemma rightDerivatives : rightPiece.derivative.eval 1 = 1 ∧
    rightPiece.derivative.derivative.eval 1 = -3 ∧ rightPiece.derivative.derivative.eval 2 = 0 := by
  norm_num [rightPiece, derivative_sub, derivative_add, derivative_C_mul_X, derivative_C_mul_X_pow]

private noncomputable def joined (x : ℝ) : ℝ := if x ≤ 1 then leftPiece.eval x else rightPiece.eval x

private lemma joined_left : Set.EqOn joined leftPiece.eval (Set.Icc 0 1) := by
  intro x hx
  exact ite_eq_left hx.2

private lemma joined_right : Set.EqOn joined rightPiece.eval (Set.Icc 1 2) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simpa only [joined, le_rfl, ite_true] using leftValues.2.trans rightValues.1.symm
  · exact ite_eq_right h.not_ge

-- Supply the independently calculated endpoint values and derivatives to the public API.
example : IsNaturalCubicSpline ![0, 1, 2] ![0, 2, 2] joined := by
  apply isNaturalCubicSpline_iff.mpr
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, ![leftPiece, rightPiece], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (0 : ℝ) < 1
      norm_num
    · change (1 : ℝ) < 2
      norm_num
  · intro i
    fin_cases i
    · exact ⟨leftDegree, joined_left⟩
    · exact ⟨rightDegree, joined_right⟩
  · intro i
    fin_cases i
    · exact leftValues
    · exact rightValues
  · intro i
    fin_cases i
    exact ⟨leftDerivatives.1.trans rightDerivatives.1.symm,
      leftDerivatives.2.1.trans rightDerivatives.2.1.symm⟩
  · exact leftDerivatives.2.2
  · exact rightDerivatives.2.2

-- One piece: no interior conditions, and the continuation need not be affine or continuous.
example : IsNaturalCubicSpline ![0, 1] ![0, 1]
    (fun x => if x ∈ Set.Icc (0 : ℝ) 1 then x else 99) := by
  apply isNaturalCubicSpline_iff.mpr
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, fun _ => X, ?_, ?_, fun i => Fin.elim0 i, ?_, ?_⟩
  · intro i
    fin_cases i
    change (0 : ℝ) < 1
    norm_num
  · intro i
    fin_cases i
    refine ⟨by simp, ?_⟩
    intro x hx
    change x ∈ Set.Icc (0 : ℝ) 1 at hx
    change (if x ∈ Set.Icc (0 : ℝ) 1 then x else 99) = (X : ℝ[X]).eval x
    simp [hx]
  · intro i
    fin_cases i
    change (X : ℝ[X]).eval 0 = 0 ∧ (X : ℝ[X]).eval 1 = 1
    simp
  · simp
  · simp

-- Any alternative piece would agree with the given polynomial on infinitely many points.
private lemma onePiece_endpoints {q : ℝ[X]} {y : Fin 2 → ℝ}
    (h : IsNaturalCubicSpline ![0, 1] y q.eval) :
    q.derivative.derivative.eval 0 = 0 ∧ q.derivative.derivative.eval 1 = 0 := by
  obtain ⟨_, p, hp, _, _, hl, hr⟩ := isNaturalCubicSpline_iff.mp h
  have hEq := q.eq_of_infinite_eval_eq (p 0) <|
    (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono (hp 0).2
  rw [hEq]
  exact ⟨hl, hr⟩

-- A cubic that meets the left but not the right natural condition.
example : ¬ IsNaturalCubicSpline ![0, 1] ![0, 1] (X ^ 3 : ℝ[X]).eval := by
  intro h
  have h₀ : (X ^ 3 : ℝ[X]).derivative.derivative.eval 1 = 6 := by
    norm_num [derivative_X_pow, derivative_C_mul_X_pow]
  exact (by norm_num : (6 : ℝ) ≠ 0) (h₀.symm.trans (onePiece_endpoints h).2)

-- A cubic that meets the right but not the left natural condition.
example : ¬ IsNaturalCubicSpline ![0, 1] ![-1, 0] ((X - C 1) ^ 3 : ℝ[X]).eval := by
  intro h
  have h₀ : ((X - C 1) ^ 3 : ℝ[X]).derivative.derivative.eval 0 = -6 := by
    norm_num [derivative_pow, derivative_mul, derivative_X_sub_C]
  exact (by norm_num : (-6 : ℝ) ≠ 0) (h₀.symm.trans (onePiece_endpoints h).1)

-- The pieces 0, (X - 1)^3 and 1 interpolate (0, 0, 1, 1) with zero outer curvatures.
-- The derivatives match at 1, but the slopes and second derivatives differ at 2.
private noncomputable def middlePiece : ℝ[X] := (X - C 1) ^ 3

private noncomputable def lateJoin (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else if x ≤ 2 then middlePiece.eval x else 1

private lemma middleJets :
    (middlePiece.eval 1 = 0 ∧ middlePiece.derivative.eval 1 = 0 ∧
      middlePiece.derivative.derivative.eval 1 = 0) ∧
    (middlePiece.eval 2 = 1 ∧ middlePiece.derivative.eval 2 = 3 ∧
      middlePiece.derivative.derivative.eval 2 = 6) := by
  norm_num [middlePiece, derivative_pow, derivative_mul, derivative_X_sub_C]

private lemma lateJoin_middle : Set.EqOn lateJoin middlePiece.eval (Set.Icc 1 2) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simpa only [lateJoin, le_rfl, ite_true] using middleJets.1.1.symm
  · simp only [lateJoin, ite_eq_right h.not_ge, ite_eq_left hx.2]

private lemma lateJoin_right : Set.EqOn lateJoin (1 : ℝ[X]).eval (Set.Icc 2 3) := by
  intro x hx
  have h₁ : (1 : ℝ) < x := (by norm_num : (1 : ℝ) < 2).trans_le hx.1
  rcases hx.1.eq_or_lt with h | h
  · subst x
    simpa only [lateJoin, ite_eq_right h₁.not_ge, le_rfl, ite_true, eval_one] using middleJets.2.1
  · simp only [lateJoin, ite_eq_right h₁.not_ge, ite_eq_right h.not_ge, eval_one]

example : ¬ IsNaturalCubicSpline ![0, 1, 2, 3] ![0, 0, 1, 1] lateJoin := by
  intro h
  obtain ⟨_, p, hp, _, hj, _, _⟩ := isNaturalCubicSpline_iff.mp h
  -- Agreement on each nontrivial interval forces any proposed pieces to be these polynomials.
  have hm : p 1 = middlePiece := (p 1).eq_of_infinite_eval_eq _ <|
    (Set.Icc_infinite (by norm_num : (1 : ℝ) < 2)).mono ((hp 1).2.symm.trans lateJoin_middle)
  have hr : p 2 = 1 := (p 2).eq_of_infinite_eval_eq _ <|
    (Set.Icc_infinite (by norm_num : (2 : ℝ) < 3)).mono ((hp 2).2.symm.trans lateJoin_right)
  have hs : (p 1).derivative.eval 2 = (p 2).derivative.eval 2 := (hj (1 : Fin 2)).1
  rw [hm, hr, middleJets.2.2.1] at hs
  norm_num at hs

-- The pieces 0 and 3(X - 1)^2 - (X - 1)^3 meet every condition except the join curvature.
private noncomputable def curvaturePiece : ℝ[X] := C 3 * (X - C 1) ^ 2 - (X - C 1) ^ 3

private noncomputable def curvatureJoin (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else curvaturePiece.eval x

private lemma curvatureJets :
    curvaturePiece.eval 1 = 0 ∧ curvaturePiece.eval 2 = 2 ∧
    curvaturePiece.derivative.eval 1 = 0 ∧
    curvaturePiece.derivative.derivative.eval 2 = 0 ∧
    curvaturePiece.derivative.derivative.eval 1 = 6 := by
  norm_num [curvaturePiece, derivative_sub, derivative_pow, derivative_mul, derivative_X_sub_C]

example : StrictMono (![0, 1, 2] : Fin 3 → ℝ) ∧
    (0 : ℝ[X]).natDegree ≤ 3 ∧ curvaturePiece.natDegree ≤ 3 := by
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, by simp, ?_⟩
  · intro i
    fin_cases i
    · change (0 : ℝ) < 1
      norm_num
    · change (1 : ℝ) < 2
      norm_num
  · have hShift : (X - C (1 : ℝ)).natDegree ≤ 1 := by
      simpa using natDegree_sub_le (X : ℝ[X]) (C 1)
    have hSquare : ((X - C (1 : ℝ)) ^ 2).natDegree ≤ 2 :=
      natDegree_pow_le_of_le 2 hShift
    have hQuad : (C (3 : ℝ) * (X - C 1) ^ 2).natDegree ≤ 0 + 2 :=
      natDegree_mul_le_of_le (by simp) hSquare
    exact natDegree_sub_le_of_le (hQuad.trans (by decide : 0 + 2 ≤ 3))
      (natDegree_pow_le_of_le 3 hShift)

example : (0 : ℝ[X]).eval 0 = 0 ∧ (0 : ℝ[X]).eval 1 = 0 ∧
    (0 : ℝ[X]).derivative.eval 1 = curvaturePiece.derivative.eval 1 ∧
    (0 : ℝ[X]).derivative.derivative.eval 0 = 0 := by
  simp [curvatureJets.2.2.1]

example : ¬ IsNaturalCubicSpline ![0, 1, 2] ![0, 0, 2] curvatureJoin := by
  intro h
  obtain ⟨_, p, hp, _, hj, _, _⟩ := isNaturalCubicSpline_iff.mp h
  have hLeft : Set.EqOn curvatureJoin (0 : ℝ[X]).eval (Set.Icc 0 1) := by
    intro x hx
    simp [curvatureJoin, hx.2]
  have hRight : Set.EqOn curvatureJoin curvaturePiece.eval (Set.Icc 1 2) := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simp [curvatureJoin, curvatureJets.1]
    · simp [curvatureJoin, h.not_ge]
  have hl : p 0 = 0 := (p 0).eq_of_infinite_eval_eq _ <|
    (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono ((hp 0).2.symm.trans hLeft)
  have hr : p 1 = curvaturePiece := (p 1).eq_of_infinite_eval_eq _ <|
    (Set.Icc_infinite (by norm_num : (1 : ℝ) < 2)).mono ((hp 1).2.symm.trans hRight)
  have hc : (p 0).derivative.derivative.eval 1 = (p 1).derivative.derivative.eval 1 := (hj 0).2
  rw [hl, hr, curvatureJets.2.2.2.2] at hc
  norm_num at hc

-- Repeated knots are invalid even for a constant function with zero curvature.
example : ¬ IsNaturalCubicSpline ![0, 0] ![0, 0] (fun _ => 0) := by
  intro h
  have hlt := (isNaturalCubicSpline_iff.mp h).1 (show (0 : Fin 2) < 1 by decide)
  exact (lt_irrefl (0 : ℝ)) hlt
