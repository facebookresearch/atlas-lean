/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeSubmodularityCorrection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : Finset (Fin n) → ℝ)
    (square : ∀ (S : Finset (Fin n)) (i j : Fin n), i∉S → j∉S → i≠j →
      f (insert i (insert j S))-f (insert i S)-f (insert j S)+f S≤0) (A B : Finset (Fin n)) :
    f (A∪B)+f (A∩B)≤f A+f B := by
  obtain ⟨least,bound⟩ := cube_submodularity_correction f
  have upper : ((insert (0:ℝ) ((univ.filter fun u : Finset (Fin n) × Fin n × Fin n =>
      u.2.1∉u.1 ∧ u.2.2∉u.1 ∧ u.2.1≠u.2.2).image fun u =>
      f (insert u.2.1 (insert u.2.2 u.1))-f (insert u.2.1 u.1)-f (insert u.2.2 u.1)+f u.1)).max'
      (insert_nonempty ..))≤0 := by
    apply max'_le; intro x hx; rcases mem_insert.mp hx with rfl|mem
    · exact le_rfl
    · obtain ⟨⟨S,i,j⟩,hs,rfl⟩ := mem_image.mp mem; obtain ⟨a,b,c⟩ := (mem_filter.mp hs).2
      exact square S i j a b c
  have zero := le_antisymm upper least.1.1; have test := bound A B; rw [zero] at test
  linarith
