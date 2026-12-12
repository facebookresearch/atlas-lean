/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace WantedExt.Biology.CountMatrixCoordinateStorageWanted

/-- Coordinate storage for a finite count matrix in Matrix Market's general integer
coordinate format. The size line records the row count, column count and number of data
records. Each data record contains a one-based row index, a one-based column index and the
integer value at that matrix position. Only nonzero entries are stored: every stored value is
positive, no coordinate occurs twice, and every nonzero matrix entry is listed, so the number
of records is the number of nonzero entries. No ordering of records is required here.

Source: NIST, "Matrix Market Exchange Formats", coordinate format,
https://math.nist.gov/MatrixMarket/formats.html#MMformat; R. F. Boisvert, R. Pozo and
K. Remington, "The Matrix Market Exchange Formats: Initial Design", NISTIR 5935 (1996).
This specifies storage data and does not assert an encoding round trip. -/
public noncomputable def coordinateStorage (numRows numCols : ℕ)
    (counts : Matrix (Fin numRows) (Fin numCols) ℤ)
    (h_counts : ∀ (i : Fin numRows) (j : Fin numCols), 0 ≤ counts i j) :
    { storage : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℤ) //
      storage.1 = (numRows, numCols, storage.2.length) ∧
      (∀ record ∈ storage.2, ∃ (i : Fin numRows) (j : Fin numCols),
        record = (i.val + 1, j.val + 1, counts i j)) ∧
      (∀ record ∈ storage.2, 0 < record.2.2) ∧
      (storage.2.map fun record => (record.1, record.2.1)).Nodup ∧
      (∀ (i : Fin numRows) (j : Fin numCols), counts i j ≠ 0 →
        (i.val + 1, j.val + 1, counts i j) ∈ storage.2) } := by
  classical
  let support : Finset (Fin numRows × Fin numCols) :=
    Finset.univ.filter fun ij => counts ij.1 ij.2 ≠ 0
  let records : List (ℕ × ℕ × ℤ) :=
    support.toList.map fun ij => (ij.1.val + 1, ij.2.val + 1, counts ij.1 ij.2)
  refine ⟨((numRows, numCols, records.length), records), rfl, ?_, ?_, ?_, ?_⟩
  · intro record hrecord
    simp only [records, List.mem_map] at hrecord
    obtain ⟨ij, _, rfl⟩ := hrecord
    exact ⟨ij.1, ij.2, rfl⟩
  · intro record hrecord
    simp only [records, List.mem_map] at hrecord
    obtain ⟨ij, hij, rfl⟩ := hrecord
    have hne : counts ij.1 ij.2 ≠ 0 := by
      simpa [support] using hij
    exact lt_of_le_of_ne (h_counts ij.1 ij.2) (Ne.symm hne)
  · have hinj : Function.Injective (fun ij : Fin numRows × Fin numCols =>
        (ij.1.val + 1, ij.2.val + 1)) := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext (Nat.add_right_cancel h.1))
        (Fin.ext (Nat.add_right_cancel h.2))
    simpa [records, Function.comp_def] using support.nodup_toList.map hinj
  · intro i j hij
    simp only [records, List.mem_map]
    refine ⟨(i, j), ?_, rfl⟩
    simpa [support] using hij

end WantedExt.Biology.CountMatrixCoordinateStorageWanted
