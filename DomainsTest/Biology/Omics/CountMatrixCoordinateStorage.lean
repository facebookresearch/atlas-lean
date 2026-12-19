/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.CountMatrixCoordinateStorage
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Omics.CountMatrixCoordinateStorage

open scoped Matrix
open WantedExt.Biology.CountMatrixCoordinateStorageWanted

private def counts : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 1, 3]

private theorem counts_nonneg (i : Fin 2) (j : Fin 2) : 0 ≤ counts i j := by
  fin_cases i <;> fin_cases j <;> norm_num [counts]

private noncomputable def storage := coordinateStorage 2 2 counts counts_nonneg

example : storage.val.1 = (2, 2, storage.val.2.length) := storage.property.1

example : (1, 1, 2) ∈ storage.val.2 := by
  exact storage.property.2.2.2.2 0 0 (by norm_num [counts])

example : (2, 1, 1) ∈ storage.val.2 := by
  exact storage.property.2.2.2.2 1 0 (by norm_num [counts])

example : (2, 2, 3) ∈ storage.val.2 := by
  exact storage.property.2.2.2.2 1 1 (by norm_num [counts])

example : (1, 2, 0) ∉ storage.val.2 := by
  intro h
  have := storage.property.2.2.1 (1, 2, 0) h
  norm_num at this

example : (storage.val.2.map fun record => (record.1, record.2.1)).Nodup :=
  storage.property.2.2.2.1

private def zeroCounts : Matrix (Fin 2) (Fin 2) ℤ := 0

private theorem zeroCounts_nonneg (i : Fin 2) (j : Fin 2) : 0 ≤ zeroCounts i j := by
  simp [zeroCounts]

private noncomputable def zeroStorage := coordinateStorage 2 2 zeroCounts zeroCounts_nonneg

example : zeroStorage.val.2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro record hrecord
  obtain ⟨i, j, rfl⟩ := zeroStorage.property.2.1 record hrecord
  have hpos := zeroStorage.property.2.2.1 (i.val + 1, j.val + 1, zeroCounts i j) hrecord
  simp [zeroCounts] at hpos

private def noRows : Matrix (Fin 0) (Fin 3) ℤ := fun i => Fin.elim0 i

private theorem noRows_nonneg (i : Fin 0) (j : Fin 3) : 0 ≤ noRows i j := Fin.elim0 i

private noncomputable def noRowStorage := coordinateStorage 0 3 noRows noRows_nonneg

private theorem noRowStorage_records : noRowStorage.val.2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro record hrecord
  obtain ⟨i, _⟩ := noRowStorage.property.2.1 record hrecord
  exact Fin.elim0 i

example : noRowStorage.val.1 = (0, 3, 0) := by
  simpa [noRowStorage_records] using noRowStorage.property.1

end DomainsTest.Biology.Omics.CountMatrixCoordinateStorage
