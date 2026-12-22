/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CutVertexDistanceDeterminant
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directed two-leg tests for one-vertex gluing

Compute the two leg determinants and cofactor sums directly, as well as those of the glued
matrix. Then apply the public theorem to the same singular example. The explicit vertex order
is root, left, right.
-/

namespace Matrix.CutVertexDistance.Tests

private abbrev Tip := Fin 1
private abbrev Pair := Unit ⊕ Tip
private abbrev Triple := Unit ⊕ (Tip ⊕ Tip)

private def pairOrder : Fin 2 ≃ Pair where
  toFun := ![.inl (), .inr 0]
  invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by
    rcases i with u | j
    · rfl
    · fin_cases j; rfl

private def tripleOrder : Fin 3 ≃ Triple where
  toFun := ![.inl (), .inr (.inl 0), .inr (.inr 0)]
  invFun := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by
    rcases i with u | (j | j)
    · rfl
    · fin_cases j; rfl
    · fin_cases j; rfl

private def leg (r c : ℤ) : Matrix Pair Pair ℤ := of fun i j ↦
  match i, j with
  | .inl _, .inr _ => r
  | .inr _, .inl _ => c
  | _, _ => 0

private abbrev path (r : ℤ) := glueAtVertex (leg r 2) (leg 3 5)

-- Both axes are reordered by the same equivalence; summing the adjugate is unchanged.
private lemma cofactorSum_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix n n ℤ) :
    cofactorSum (M.submatrix e e) = cofactorSum M := by
  simp only [cofactorSum, adjugate_submatrix_equiv_self, submatrix_apply]
  simp_rw [e.sum_comp]
  exact e.sum_comp (fun i ↦ ∑ j, M.adjugate i j)

private lemma leg_rows (r c : ℤ) : (leg r c).submatrix pairOrder pairOrder = !![0, r; c, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma leg_values (r c : ℤ) :
    (leg r c).det = -(r * c) ∧ cofactorSum (leg r c) = -r - c := by
  rw [← det_submatrix_equiv_self pairOrder (leg r c), ← cofactorSum_submatrix pairOrder (leg r c),
    leg_rows]
  simp [cofactorSum, adjugate_fin_two_of, Fin.sum_univ_succ, sub_eq_add_neg]

example : (leg 1 2).det = -2 ∧ cofactorSum (leg 1 2) = -3 := by simpa using leg_values 1 2
example : (leg 3 5).det = -15 ∧ cofactorSum (leg 3 5) = -8 := by simpa using leg_values 3 5

private lemma path_rows (r : ℤ) : (path r).submatrix tripleOrder tripleOrder =
    !![0, r, 3; 2, 0, 5; 5, 5 + r, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

example : (path 1).submatrix tripleOrder tripleOrder = !![0, 1, 3; 2, 0, 5; 5, 6, 0] :=
  path_rows 1

example : ¬ (path 1).IsSymm := by
  intro h
  have h' : (2 : ℤ) = 1 := congrFun (congrFun h (.inl ())) (.inr (.inl 0))
  contradiction

private lemma path_values (r : ℤ) :
    (path r).det = 30 + 31 * r ∧ cofactorSum (path r) = 16 + 8 * r := by
  rw [← det_submatrix_equiv_self tripleOrder (path r), ← cofactorSum_submatrix tripleOrder (path r),
    path_rows]
  constructor <;> simp [det_fin_three, cofactorSum, adjugate_fin_three_of, Fin.sum_univ_succ] <;>
    ring

example : (path 1).det = 61 ∧ cofactorSum (path 1) = 24 := by simpa using path_values 1

-- A zero outward weight makes the left leg singular, but not the full matrix.
example : (leg 0 2).det = 0 ∧ cofactorSum (leg 0 2) = -2 := by simpa using leg_values 0 2
example : (path 0).det = 30 ∧ cofactorSum (path 0) = 16 := by simpa using path_values 0

-- The public gluing identities give the same numbers using only the two leg computations.
example : cofactorSum (path 0) = 16 ∧ (path 0).det = 30 := by
  have h := cofactorSum_and_det_glueAtVertex (leg 0 2) (leg 3 5) rfl rfl
  rw [(leg_values 0 2).1, (leg_values 0 2).2, (leg_values 3 5).1, (leg_values 3 5).2] at h
  norm_num [path] at h ⊢
  exact h

private abbrev hub : Matrix (Unit ⊕ Fin 0) (Unit ⊕ Fin 0) ℤ := 0

-- The hub's only cofactor is its empty minor, of determinant one.
example : hub.toBlocks₂₂.det = 1 ∧ hub.det = 0 ∧ cofactorSum hub = 1 := by
  have hcard : Fintype.card (Unit ⊕ Fin 0) = 1 := by decide
  refine ⟨det_isEmpty, ?_, ?_⟩
  · exact det_eq_elem_of_card_eq_one hcard (.inl ())
  · simp [cofactorSum, Fintype.sum_sum_type, adjugate_apply, det_eq_elem_of_card_eq_one hcard
      (.inl ())]

-- An empty left wing leaves precisely the right leg, up to the vertex enumeration.
private def withoutEmptyWing : Pair ≃ Unit ⊕ (Fin 0 ⊕ Tip) :=
  Equiv.sumCongr (Equiv.refl Unit) (Equiv.emptySum (Fin 0) Tip).symm

example : (glueAtVertex hub (leg 3 5)).det = -15 ∧
    cofactorSum (glueAtVertex hub (leg 3 5)) = -8 := by
  have h : (glueAtVertex hub (leg 3 5)).submatrix withoutEmptyWing withoutEmptyWing = leg 3 5 := by
    ext i j
    rcases i with u | i <;> rcases j with v | j <;> rfl
  rw [← det_submatrix_equiv_self withoutEmptyWing (glueAtVertex hub (leg 3 5)),
    ← cofactorSum_submatrix withoutEmptyWing (glueAtVertex hub (leg 3 5)), h]
  simpa using leg_values 3 5

-- Break exactly the left-to-right cross distance; neither leg changes.
private def corrupted : Matrix Triple Triple ℤ :=
  (path 1).updateRow (.inr (.inl 0))
    (Function.update ((path 1) (.inr (.inl 0))) (.inr (.inr 0)) 4)

private lemma corrupted_det : corrupted.det = 56 := by
  have h : corrupted.submatrix tripleOrder tripleOrder = !![0, 1, 3; 2, 0, 4; 5, 6, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← det_submatrix_equiv_self tripleOrder corrupted, h, det_fin_three]
  decide

private lemma corrupted_det_ne_predicted : corrupted.det ≠ 61 := by
  rw [corrupted_det]
  decide

example : corrupted.det ≠
    (leg 1 2).det * cofactorSum (leg 3 5) + cofactorSum (leg 1 2) * (leg 3 5).det := by
  rw [(leg_values 1 2).1, (leg_values 3 5).2, (leg_values 1 2).2, (leg_values 3 5).1]
  exact corrupted_det_ne_predicted

end Matrix.CutVertexDistance.Tests
