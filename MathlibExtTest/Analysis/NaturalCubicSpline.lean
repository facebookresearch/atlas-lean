/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.NaturalCubicSpline
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Natural cubic spline existence and uniqueness tests

The theorem is tested with four nonuniform knots, nonzero interior curvatures,
values inside the knot intervals, and distinct exterior continuations. A
nonconstant one-piece instance checks the case with no interior joins.
-/

namespace MathlibExtTest.Analysis.NaturalCubicSpline

open MathlibExt.Interpolation Polynomial

private noncomputable def leftPiece : ℝ[X] :=
  C (-5 / 8) * X ^ 3 + C 0 * X ^ 2 + C (21 / 8) * X + C 0

private noncomputable def middlePiece : ℝ[X] :=
  C (5 / 8) * X ^ 3 + C (-15 / 4) * X ^ 2 + C (51 / 8) * X + C (-5 / 4)

private noncomputable def rightPiece : ℝ[X] :=
  C (-5 / 8) * X ^ 3 + C (15 / 2) * X ^ 2 + C (-219 / 8) * X + C (65 / 2)

private noncomputable def spline (x : ℝ) : ℝ :=
  if x ≤ 1 then leftPiece.eval x else if x ≤ 3 then middlePiece.eval x else rightPiece.eval x

private lemma knots_strictMono : StrictMono (![0, 1, 3, 4] : Fin 4 → ℝ) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num

private lemma spline_isNatural : IsNaturalCubicSpline ![0, 1, 3, 4] ![0, 2, 1, 3] spline := by
  apply isNaturalCubicSpline_iff.mpr
  refine ⟨knots_strictMono, ![leftPiece, middlePiece, rightPiece], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨natDegree_cubic_le, ?_⟩
      intro x hx
      exact ite_eq_left hx.2
    · refine ⟨natDegree_cubic_le, ?_⟩
      intro x hx
      change x ∈ Set.Icc (1 : ℝ) 3 at hx
      change spline x = middlePiece.eval x
      rcases hx.1.eq_or_lt with h | h
      · subst x
        norm_num [spline, leftPiece, middlePiece]
      · simp only [spline, ite_eq_right h.not_ge, ite_eq_left hx.2]
    · refine ⟨natDegree_cubic_le, ?_⟩
      intro x hx
      change x ∈ Set.Icc (3 : ℝ) 4 at hx
      change spline x = rightPiece.eval x
      have h1 : ¬ x ≤ 1 := not_le.mpr (lt_of_lt_of_le (by norm_num) hx.1)
      rcases hx.1.eq_or_lt with h | h
      · subst x
        norm_num [spline, middlePiece, rightPiece]
      · simp only [spline, ite_eq_right h1, ite_eq_right h.not_ge]
  · intro i
    fin_cases i <;> norm_num [leftPiece, middlePiece, rightPiece]
  · intro i
    fin_cases i <;>
      norm_num [leftPiece, middlePiece, rightPiece, derivative_add, derivative_C_mul_X_pow,
        derivative_C_mul_X]
  · norm_num [leftPiece, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X]
  · change rightPiece.derivative.derivative.eval 4 = 0
    norm_num [rightPiece, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X]

example : ∃ s : ℝ → ℝ, IsNaturalCubicSpline ![0, 1, 3, 4] ![0, 2, 1, 3] s ∧
    s (1 / 2) = 79 / 64 ∧ s 2 = 3 / 2 ∧ s (7 / 2) = 113 / 64 := by
  obtain ⟨s, hs⟩ := (exists_isNaturalCubicSpline_and_eqOn
    (y := ![0, 2, 1, 3]) knots_strictMono).1
  have heq := (exists_isNaturalCubicSpline_and_eqOn knots_strictMono).2 s spline hs spline_isNatural
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · rw [heq (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 4)]
    norm_num [spline, leftPiece]
  · rw [heq (by norm_num : (2 : ℝ) ∈ Set.Icc 0 4)]
    norm_num [spline, middlePiece]
  · rw [heq (by norm_num : (7 / 2 : ℝ) ∈ Set.Icc 0 4)]
    norm_num [spline, rightPiece]

private noncomputable def continuation (c x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 4 then spline x else c

private lemma continuation_isNatural (c : ℝ) :
    IsNaturalCubicSpline ![0, 1, 3, 4] ![0, 2, 1, 3] (continuation c) := by
  obtain ⟨ht, p, hp, hy, hj, hl, hr⟩ := isNaturalCubicSpline_iff.mp spline_isNatural
  apply isNaturalCubicSpline_iff.mpr
  refine ⟨ht, p, ?_, hy, hj, hl, hr⟩
  intro i
  refine ⟨(hp i).1, ?_⟩
  intro x hx
  have hx0 : x ∈ Set.Icc (0 : ℝ) 4 :=
    ⟨(ht.monotone (Fin.zero_le _)).trans hx.1,
      hx.2.trans (ht.monotone (Fin.le_last _))⟩
  simpa only [continuation, ite_eq_left hx0] using (hp i).2 hx

example : Set.EqOn (continuation 7) (continuation 9) (Set.Icc (0 : ℝ) 4) ∧
    continuation 7 ≠ continuation 9 := by
  refine ⟨(exists_isNaturalCubicSpline_and_eqOn knots_strictMono).2 _ _
    (continuation_isNatural 7) (continuation_isNatural 9), ?_⟩
  intro h
  have := congr_fun h (-1)
  norm_num [continuation] at this

example : ∃ s : ℝ → ℝ, IsNaturalCubicSpline ![1, 3] ![2, 6] s ∧ s 2 = 4 := by
  have ht : StrictMono (![1, 3] : Fin 2 → ℝ) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    norm_num
  have hlinear : IsNaturalCubicSpline ![1, 3] ![2, 6] (C 2 * X : ℝ[X]).eval := by
    apply isNaturalCubicSpline_iff.mpr
    refine ⟨ht, fun _ => C 2 * X, ?_, ?_, fun i => Fin.elim0 i, ?_, ?_⟩
    · intro i
      refine ⟨?_, fun _ _ => rfl⟩
      simp
    · intro i
      fin_cases i
      norm_num
    · simp
    · simp
  obtain ⟨s, hs⟩ := (exists_isNaturalCubicSpline_and_eqOn (y := ![2, 6]) ht).1
  have heq := (exists_isNaturalCubicSpline_and_eqOn ht).2 s _ hs hlinear
  refine ⟨s, hs, ?_⟩
  rw [heq (by norm_num : (2 : ℝ) ∈ Set.Icc 1 3)]
  norm_num

end MathlibExtTest.Analysis.NaturalCubicSpline
