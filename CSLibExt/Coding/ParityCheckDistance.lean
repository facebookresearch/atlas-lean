/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode

/-!
# Minimum distance from parity-check columns

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.3, Proposition 2.3.7, p. 39.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Finset Matrix

variable {F ι ρ : Type*} [Field F] [Fintype ι]

private theorem syndrome_eq_column_sum (H : Matrix ρ ι F) (x : ι → F) :
    syndrome H x = ∑ i, x i • H.col i := by
  ext r
  simp [syndrome, mulVec, dotProduct, Finset.sum_apply, mul_comm, Matrix.col]

open scoped Classical in
/-- **Minimum distance from parity checks.** For a matrix $H$ over a field $F$ with finitely many
columns, the distance of the code defined by $H$ is the least number of column positions whose
columns are linearly dependent. Equal column vectors
at different positions keep their separate indices. When there is no dependent set of
columns, the distance is $\infty$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.3, Proposition 2.3.7, p. 39, for finite-field codes of finite
distance. The statement here also covers arbitrary fields and the zero code. -/
theorem minDist_ofParityCheck_eq_min_card_dependent [DecidableEq F] (H : Matrix ρ ι F) :
    (ofParityCheck H).minDist =
      ((univ.filter (fun s : Finset ι ↦ ¬ LinearIndepOn F H.col (s : Set ι))).image card).min := by
  classical
  rw [minDist_eq_minWeight]
  apply le_antisymm
  · apply Finset.le_min
    intro k hk
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hk
    obtain ⟨f, hsum, i, hi, hfi⟩ := not_linearIndepOn_finset_iff.mp (mem_filter.mp hs).2
    let x (j : ι) := if j ∈ s then f j else 0
    have hx : x ∈ ofParityCheck H := by
      rw [mem_ofParityCheck, syndrome_eq_column_sum, ← hsum]
      simp [x, ite_smul]
    have hx' : x ≠ 0 := fun h ↦ hfi (by simpa [x, hi] using congrFun h i)
    have hle : hammingNorm x ≤ s.card := by
      apply card_le_card
      intro j hj
      by_contra h
      exact (mem_filter.mp hj).2 (by simp [x, h])
    exact (minWeight_le hx hx').trans (ENat.natCast_le_natCast.mpr hle)
  · apply le_minWeight_iff.mpr
    intro x hx hne
    let s := univ.filter fun i ↦ x i ≠ 0
    apply Finset.min_le
    refine mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    apply not_linearIndepOn_finset_iff.mpr
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨x, ?_, i, mem_filter.mpr ⟨mem_univ _, hi⟩, hi⟩
    have h := mem_ofParityCheck.mp hx
    rw [syndrome_eq_column_sum] at h
    exact (sum_subset (subset_univ s) fun j _ hj ↦ by
      have hz : x j = 0 := by simpa [s] using hj
      simp [hz]).trans h

end Cslib.CodingTheory.LinearCode
