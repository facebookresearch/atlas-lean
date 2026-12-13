/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PencilDiscriminantDegree
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Matrix.PencilDiscriminantTests

open Polynomial

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

private theorem formula {R : Type*} [CommRing R] [Nontrivial R] (B : Mat R) :
    B.charpoly.discr = (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 := by
  rw [discr_of_degree_eq_two (by simp), charpoly_fin_two]
  simp [coeff_X_pow, trace_fin_two, det_fin_two]; ring

private noncomputable def A : Mat ℚ := !![0, 1; -1, 0]
private noncomputable def S : Mat ℚ := !![1, 0; 0, -1]

-- Both roots are rational: the n(n−1) upper bound is attained for n=2.
private theorem sharp : pencilDiscriminant A S = 4 * (X ^ 2 - 1) := by
  unfold pencilDiscriminant; rw [formula]; simp [A, S]; ring

example : (pencilDiscriminant A S).natDegree = 2 ∧
    {t : ℚ | ¬ (A + t • S).charpoly.Separable} = ({-1, 1} : Set ℚ) := by
  have hs : S.charpoly.Separable := (charpoly_discr_eq_det_trace_powers S).2.mpr (by
    rw [formula]; norm_num [S])
  refine ⟨(pencilDiscriminant_degree_of_separable A S hs).1, ?_⟩
  ext t; change (¬ (A + t • S).charpoly.Separable) ↔ t = -1 ∨ t = 1
  rw [(charpoly_discr_eq_det_trace_powers _).2, not_not,
    ← (pencilDiscriminant_coeff_bound A S).2.2 t, sharp]
  simp only [eval_mul, eval_ofNat, eval_sub, eval_pow, eval_X, eval_one, mul_eq_zero,
    sub_eq_zero, sq_eq_one_iff]; tauto

-- A nonzero nilpotent direction instead yields x²−t, whose discriminant is linear.
private noncomputable def B : Mat ℚ := !![0, 0; 1, 0]
private noncomputable def N : Mat ℚ := !![0, 1; 0, 0]

example : ¬ N.charpoly.Separable ∧ pencilDiscriminant B N = 4 * X ∧
    (pencilDiscriminant B N).natDegree = 1 := by
  have h : pencilDiscriminant B N = 4 * X := by
    unfold pencilDiscriminant; rw [formula]; simp [B, N]
  refine ⟨?_, h, ?_⟩
  · rw [(charpoly_discr_eq_det_trace_powers N).2, not_not, formula]; norm_num [N]
  · rw [h]; change (C (4 : ℚ) * X).natDegree = 1; rw [natDegree_C_mul (by norm_num), natDegree_X]

-- The binary direction has nonsplit characteristic polynomial x²+x+1. Its discriminant
-- is one, but the pencil has a double exceptional parameter: the formal degree is still two.
private def binary : Mat (ZMod 2) := !![0, 1; 1, 1]

example : binary.charpoly.Separable ∧ pencilDiscriminant (0 : Mat (ZMod 2)) binary = X ^ 2 := by
  have h4 : (4 : ZMod 2) = 0 := by decide
  constructor
  · apply (charpoly_discr_eq_det_trace_powers binary).2.mpr
    rw [formula, h4]; simp [binary]
  · unfold pencilDiscriminant; rw [formula]
    have h : (4 : (ZMod 2)[X]) = 0 := by change C (4 : ZMod 2) = 0; rw [h4, map_zero]
    simp [binary, h]

end Matrix.PencilDiscriminantTests
