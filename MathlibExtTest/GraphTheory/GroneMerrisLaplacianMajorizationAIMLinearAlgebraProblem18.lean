/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.GroneMerrisLaplacianMajorizationAIMLinearAlgebraProblem18

namespace MathlibExtTest.GraphTheory.GroneMerrisLaplacianMajorizationAIMLinearAlgebraProblem18

open Finset
open MathlibExt.GraphTheory.GroneMerrisLaplacianMajorizationAIMLinearAlgebraProblem18Wanted

-- K₃ has conjugate degrees 3, 3, 0, so its Laplacian eigenvalue total is 6.
example :
    (∑ i : Fin (Fintype.card (Fin 3)),
      ((⊤ : SimpleGraph (Fin 3)).isHermitian_lapMatrix ℝ).eigenvalues₀ i) = 6 := by
  have h := (groneMerrisMajorization_holds (Fin 3) (⊤ : SimpleGraph (Fin 3))).2
  have hsum : (∑ j ∈ Icc 1 (Fintype.card (Fin 3)),
      conjugateDegree (⊤ : SimpleGraph (Fin 3)) j) = 6 := by
    decide
  rw [h, ← Nat.cast_sum, hsum]
  norm_num

/-- The 4-cycle, with edges `0-1-2-3-0`. -/
private def cycle4 : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ ((a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel cycle4.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val)))

-- C₄ has conjugate degrees 4, 4, 0, 0, so its Laplacian eigenvalue total is 8.
example :
    (∑ i : Fin (Fintype.card (Fin 4)),
      (cycle4.isHermitian_lapMatrix ℝ).eigenvalues₀ i) = 8 := by
  have h := (groneMerrisMajorization_holds (Fin 4) cycle4).2
  have hsum : (∑ j ∈ Icc 1 (Fintype.card (Fin 4)), conjugateDegree cycle4 j) = 8 := by
    decide
  rw [h, ← Nat.cast_sum, hsum]
  norm_num

-- The top Laplacian eigenvalue of C₄ is at most the first conjugate degree, 4.
example :
    (∑ i : Fin (Fintype.card (Fin 4)) with i.val < 1,
      (cycle4.isHermitian_lapMatrix ℝ).eigenvalues₀ i) ≤ 4 := by
  have h := (groneMerrisMajorization_holds (Fin 4) cycle4).1 1 (by decide)
  have hsum : (∑ j ∈ Icc 1 1, conjugateDegree cycle4 j) = 4 := by
    decide
  rw [← Nat.cast_sum, hsum] at h
  exact h

-- The top two Laplacian eigenvalues of C₄ sum to at most 8.
example :
    (∑ i : Fin (Fintype.card (Fin 4)) with i.val < 2,
      (cycle4.isHermitian_lapMatrix ℝ).eigenvalues₀ i) ≤ 8 := by
  have h := (groneMerrisMajorization_holds (Fin 4) cycle4).1 2 (by decide)
  have hsum : (∑ j ∈ Icc 1 2, conjugateDegree cycle4 j) = 8 := by
    decide
  rw [← Nat.cast_sum, hsum] at h
  exact h
