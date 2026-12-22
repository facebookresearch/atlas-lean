/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InspectionGapIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory Finset

-- One left date and two right dates, mass 3/5, admissible atoms [1/10, 3/10].
-- Every target in [1/10,3/10] is possible; minimax radius is 1/10.
example : let S := {x : ℝ | ∃ f : Fin 1 ⊕ Fin 2 → ℝ, (∀ i, f i ∈ Set.Icc (1/10) (3/10)) ∧
      (∑ i, f i) = 3/5 ∧ (∑ i : Fin 1, f (.inl i)) = x}
    S = Set.Icc (1/10) (3/10) ∧ (∀ x ∈ S, |x-1/5| ≤ 1/10) ∧
      ∀ t : ℝ, ∃ x ∈ S, 1/10 ≤ |x-t| := by
  intro S
  have h := inspection_gap_identification 1 2 (by decide) (by decide)
    (1/10) (3/10) (3/5) (by norm_num) ⟨by norm_num,by norm_num⟩
  let low : ℝ := max (((1 : ℕ) : ℝ)*(1/10)) (3/5-((2 : ℕ) : ℝ)*(3/10))
  let high : ℝ := min (((1 : ℕ) : ℝ)*(3/10)) (3/5-((2 : ℕ) : ℝ)*(1/10))
  have eq : S = Set.Icc low high := h.1
  have up : ∀ x ∈ S, |x-(low+high)/2| ≤ (high-low)/2 := h.2.2.1
  have down : ∀ t : ℝ, ∃ x ∈ S, (high-low)/2 ≤ |x-t| := h.2.2.2
  have lo : low = 1/10 := by norm_num [low]
  have hi : high = 3/10 := by norm_num [high]
  rw [lo,hi] at eq
  have mid : (low+high)/2 = 1/5 := by rw [lo,hi]; norm_num
  have rad : (high-low)/2 = 1/10 := by rw [lo,hi]; norm_num
  rw [mid,rad] at up; rw [rad] at down
  exact ⟨eq,up,down⟩
