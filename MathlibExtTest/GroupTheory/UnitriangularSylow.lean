/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.GroupTheory.UnitriangularSylow

/-! # Tests for the upper unitriangular Sylow subgroup -/

open Matrix Matrix.GeneralLinearGroup

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def upper : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j => if i ≤ j then 1 else 0

private lemma upper_triangular : upper.IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  rw [upper, Matrix.of_apply, ite_eq_right (not_le_of_gt hij)]

private lemma upper_det : upper.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular upper_triangular]
  simp [upper]

private lemma upper_apply_zero_one : upper 0 1 = 1 := by
  have h : (0 : Fin 2) ≤ 1 := by decide
  rw [upper, Matrix.of_apply, ite_eq_left h]

private def upperGL : GL (Fin 2) (ZMod 2) :=
  mkOfDetNeZero upper (by rw [upper_det]; exact one_ne_zero)

private lemma upperGL_mem : upperGL ∈ upperUnitriangular 2 2 := by
  refine mem_upperUnitriangular.mpr ⟨upper_triangular, ?_⟩
  intro i
  change upper i i = 1
  simp [upper]

example : upperGL ≠ 1 := by
  intro h
  have h01 := (Matrix.GeneralLinearGroup.ext_iff upperGL 1).mp h 0 1
  change upper 0 1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 at h01
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rw [upper_apply_zero_one, Matrix.one_apply, ite_eq_right hne] at h01
  exact one_ne_zero h01

private def lowerGL : GL (Fin 2) (ZMod 2) :=
  mkOfDetNeZero upper.transpose (by rw [Matrix.det_transpose, upper_det]; exact one_ne_zero)

example : lowerGL ∉ upperUnitriangular 2 2 := by
  intro h
  have hlt : (0 : Fin 2) < 1 := by decide
  have h10 := (mem_upperUnitriangular.mp h).1 (i := 1) (j := 0) hlt
  change upper 0 1 = 0 at h10
  rw [upper_apply_zero_one] at h10
  exact one_ne_zero h10

example : Nat.card (upperUnitriangular 2 2) = 2 :=
  (upperUnitriangular_sylow 2 2 (by decide)).2.2.1

example : ∃ P : Sylow 2 (GL (Fin 2) (ZMod 2)),
    (P : Subgroup (GL (Fin 2) (ZMod 2))) = upperUnitriangular 2 2 ∧ upperGL ∈ P := by
  obtain ⟨P, hP⟩ := (upperUnitriangular_sylow 2 2 (by decide)).2.2.2
  refine ⟨P, hP, ?_⟩
  change upperGL ∈ (P : Subgroup (GL (Fin 2) (ZMod 2)))
  rw [hP]
  exact upperGL_mem

example : Nat.card (upperUnitriangular 2 1) = 1 :=
  (upperUnitriangular_sylow 2 1 (by decide)).2.2.1

example : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [(upperUnitriangular_sylow 2 2 (by decide)).1, Fin.prod_univ_two]
  decide

example : (Nat.card (GL (Fin 3) (ZMod 2))).factorization 2 = 3 :=
  (upperUnitriangular_sylow 2 3 (by decide)).2.1

-- A module importing only the public API can reduce membership definitionally.
example {p n : ℕ} [Fact p.Prime] (A : GL (Fin n) (ZMod p)) :
    A ∈ upperUnitriangular p n ↔
      (A : Matrix (Fin n) (Fin n) (ZMod p)).IsUpperTriangular ∧
        ∀ i, (A : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1 :=
  Iff.rfl
