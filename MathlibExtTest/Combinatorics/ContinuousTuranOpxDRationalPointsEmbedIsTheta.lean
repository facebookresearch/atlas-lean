/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta

/-!
# Tests for rational points of embedded open planar sets

A translated open rectangle gives nonempty rational patterns in dimensions three and five.
The concrete membership checks distinguish planar membership from the zero-coordinate condition.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.7.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta

open Set MetaMathlibExt

public theorem translated_rectangle (m : ℕ) :
    (fun n : ℝ => opxD (m + 3) n {v | (v 0, v 1) ∈ Ioo (1 : ℝ) 3 ×ˢ Ioo (-2 : ℝ) (-1) ∧
      (∀ i : Fin (m + 3), 2 ≤ (i : ℕ) → v i = 0) ∧ ∀ i, ∃ q : ℚ, v i = (q : ℝ)}) =Θ[Filter.atTop]
      (fun n : ℝ => n ^ (m + 3)) := by
  apply opxD_rational_points_embed_isTheta m (isOpen_Ioo.prod isOpen_Ioo)
  exact ⟨(2, -3 / 2), by norm_num⟩

example :
    (fun n : ℝ => opxD 3 n {v | (v 0, v 1) ∈ Ioo (1 : ℝ) 3 ×ˢ Ioo (-2 : ℝ) (-1) ∧
      (∀ i : Fin 3, 2 ≤ (i : ℕ) → v i = 0) ∧ ∀ i, ∃ q : ℚ, v i = (q : ℝ)}) =Θ[Filter.atTop]
      (fun n : ℝ => n ^ 3) := translated_rectangle 0

example :
    (fun n : ℝ => opxD 5 n {v | (v 0, v 1) ∈ Ioo (1 : ℝ) 3 ×ˢ Ioo (-2 : ℝ) (-1) ∧
      (∀ i : Fin 5, 2 ≤ (i : ℕ) → v i = 0) ∧ ∀ i, ∃ q : ℚ, v i = (q : ℝ)}) =Θ[Filter.atTop]
      (fun n : ℝ => n ^ 5) := translated_rectangle 2

example :
    (![2, -3 / 2, 0] : Fin 3 → ℝ) ∈
      {v | (v 0, v 1) ∈ Ioo (1 : ℝ) 3 ×ˢ Ioo (-2 : ℝ) (-1) ∧
        (∀ i : Fin 3, 2 ≤ (i : ℕ) → v i = 0) ∧ ∀ i, ∃ q : ℚ, v i = (q : ℝ)} := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i hi
    have hi2 : i = 2 := by
      apply Fin.ext
      have := i.isLt
      omega
    subst i
    rfl
  · intro i
    fin_cases i
    · exact ⟨2, by norm_num⟩
    · exact ⟨-3 / 2, by norm_num⟩
    · exact ⟨0, by norm_num⟩

example :
    (![2, -3 / 2, 1] : Fin 3 → ℝ) ∉
      {v | (v 0, v 1) ∈ Ioo (1 : ℝ) 3 ×ˢ Ioo (-2 : ℝ) (-1) ∧
        (∀ i : Fin 3, 2 ≤ (i : ℕ) → v i = 0) ∧ ∀ i, ∃ q : ℚ, v i = (q : ℝ)} := by
  intro hv
  simpa using hv.2.1 2 (by norm_num)

end MathlibExtTest.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
