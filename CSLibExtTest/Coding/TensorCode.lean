/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.TensorCode
import Mathlib.Algebra.Field.ZMod

/-! Binary rectangular examples that distinguish a tensor code from its dual sum. -/

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode Module

private abbrev K := ZMod 2

-- A column must vanish at index 1; a row must vanish at index 2.
private def C : LinearCode K (Fin 2) := (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 1).ker
private def D : LinearCode K (Fin 3) := (LinearMap.proj (R := K) (φ := fun _ : Fin 3 => K) 2).ker
private def unitAt (p : Fin 2 × Fin 3) : Fin 2 × Fin 3 → K := fun q => if q = p then 1 else 0

private theorem column_iff (x : Fin 2 × Fin 3 → K) :
    x ∈ columnCode C (Fin 3) ↔ ∀ j, x (1, j) = 0 := mem_columnCode

private theorem row_iff (x : Fin 2 × Fin 3 → K) :
    x ∈ rowCode (Fin 2) D ↔ ∀ i, x (i, 2) = 0 := mem_rowCode

example : unitAt (0, 1) ∈ tensorCode C D := by
  apply mem_tensorCode.mpr
  constructor
  · intro j; change unitAt (0, 1) (1, j) = 0; simp [unitAt]
  · intro i; change unitAt (0, 1) (i, 2) = 0; simp [unitAt]

-- The sum of the two off-corner units is in neither individual summand.
private def cross : Fin 2 × Fin 3 → K := unitAt (0, 2) + unitAt (1, 1)

example : cross ∈ dualTensorCode C D ∧ cross ∉ columnCode C (Fin 3) ∧
    cross ∉ rowCode (Fin 2) D := by
  refine ⟨mem_dualTensorCode.mpr ⟨unitAt (0, 2), unitAt (1, 1), ?_, ?_, rfl⟩, ?_, ?_⟩
  · intro j; change unitAt (0, 2) (1, j) = 0; simp [unitAt]
  · intro i; change unitAt (1, 1) (i, 2) = 0; simp [unitAt]
  · intro h; have := (column_iff _).mp h 1; simp [cross, unitAt] at this
  · intro h; have := (row_iff _).mp h 0; simp [cross, unitAt] at this

-- No decomposition in the sum can put a one in the forbidden corner (1,2).
example : unitAt (1, 2) ∉ dualTensorCode C D := by
  intro h
  obtain ⟨u, v, hu, hv, eq⟩ := mem_dualTensorCode.mp h
  have h₁ : u (1, 2) = 0 := hu 2
  have h₂ : v (1, 2) = 0 := hv 1
  have := congrFun eq (1, 2)
  simp [Pi.add_apply, h₁, h₂, unitAt] at this

example : dual (tensorCode C.dual D.dual) = dualTensorCode C D :=
  (dualTensorCode_eq_dual C D).symm

private theorem dim_axis {n : ℕ} (i : Fin n) :
    1 + finrank K (LinearMap.proj (R := K) (φ := fun _ : Fin n => K) i).ker = n := by
  let f := LinearMap.proj (R := K) (φ := fun _ : Fin n => K) i
  have hr : f.range = ⊤ := LinearMap.range_eq_top.mpr (fun x => ⟨fun _ => x, rfl⟩)
  have hk := f.finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_self, finrank_fin_fun] at hk
  exact hk

-- The two proper codes have dimensions 1 and 2, not their ambient dimensions 2 and 3.
example : finrank K (tensorCode C D) = 2 := by
  have hC : 1 + finrank K C = 2 := dim_axis (1 : Fin 2)
  have hD : 1 + finrank K D = 3 := dim_axis (2 : Fin 3)
  rw [finrank_tensorCode, show finrank K C = 1 by omega, show finrank K D = 2 by omega]

-- With an empty first coordinate set there is just one word: the zero word.
example (E : LinearCode K (Fin 3)) : finrank K (tensorCode (⊤ : LinearCode K (Fin 0)) E) = 0 := by
  rw [finrank_tensorCode]
  simp
