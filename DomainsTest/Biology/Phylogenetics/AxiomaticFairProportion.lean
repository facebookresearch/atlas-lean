/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.AxiomaticFairProportion

open Finset Domains.Biology.Phylogenetics.AxiomaticFairProportion
open Cslib.Bioinformatics.Phylogenetics.Splits

/-! On a two-leaf star, both edges are pendant. Its scores recover their individual lengths. -/

private def star : Finset (Finset Bool) := {univ, {true}, {false}}

private theorem isHierarchy_star : IsHierarchy univ star := by
  unfold IsHierarchy
  decide

example {γ : Finset (Finset Bool) → Finset Bool → Bool → ℝ} (h : IsDiversityIndex γ)
    (ℓ : Finset Bool → ℝ) : allocationScore γ star ℓ true = ℓ {true} := by
  have ht : ({true} : Finset Bool) ∈ star.erase univ := by decide
  have hf : ({false} : Finset Bool) ∈ star.erase univ := by decide
  have hE : star.erase univ = {{true}, {false}} := by decide
  rw [allocationScore, hE, sum_pair (by decide), (coefficient_bounds h isHierarchy_star ht).2.2
    true rfl, h.descent isHierarchy_star hf true (by decide)]
  simp

/-! The seven-leaf witness keeps every edge positive. Only the edge entering the right
triplet changes when passing between its two length assignments. -/

example : (∀ C ∈ twinTriplets.erase univ, 0 < twinLengths 1 C ∧ 0 < twinLengths 2 C) ∧
    (∀ C ∈ twinTriplets.erase univ, twinLengths 1 C ≠ twinLengths 2 C ↔ C = {3, 4, 5}) := by
  constructor
  · intro C _
    unfold twinLengths
    split_ifs <;> norm_num
  · intro C _
    by_cases h : C = {3, 4, 5}
    · subst C
      norm_num [twinLengths, show ({3, 4, 5} : Finset (Fin 7)) ≠ {0, 1, 2, 3, 4, 5} by decide]
    · simp [twinLengths, h]
