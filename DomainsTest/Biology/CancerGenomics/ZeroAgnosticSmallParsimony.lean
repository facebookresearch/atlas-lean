/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ZeroAgnosticSmallParsimony
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Tests for cost normalization, optimality and balance in zero-agnostic small parsimony. -/

namespace DomainsTest.Biology.CancerGenomics.ZeroAgnosticSmallParsimony

open Cslib.Bioinformatics.Rearrangement.ZeroAgnosticCopyNumber
open Domains.Biology.CancerGenomics.ZeroAgnosticSmallParsimony

private def edges : Finset (Fin 3 × Fin 3) := {(1, 0), (1, 2)}
private def leaves : Finset (Fin 3) := {0, 2}
private def labels : Fin 3 → Fin 1 → ℤ := ![![2], ![3], ![4]]

/-- Each of the two edges contributes `2` in unscaled delta coordinates. -/
private theorem deltaCost_labels : deltaCost edges (deltaMap ∘ labels) = 4 := by decide

/-- The total distance in copy-number coordinates is `1 + 1`, not the unscaled cost `4`. -/
private theorem copyNumberCost_labels : copyNumberCost edges labels = 2 := by
  have h := deltaCost_map_eq_two_mul edges labels
  change deltaCost edges (deltaMap ∘ labels) = _ at h
  rw [deltaCost_labels] at h
  omega

/-- The two observed leaf profiles have pairwise zero-agnostic distance `2`. -/
private theorem leafDistance : zcntDist (![2] : Fin 1 → ℤ) ![4] = 2 := by
  have h := zcntDist_closed_form.2.2.2.2.1 (![2] : Fin 1 → ℤ) ![4]
  norm_num [Fin.sum_univ_succ, deltaMap] at h
  omega

/-- The root label `3` is optimal for leaves labeled `2` and `4`, in both encodings. -/
example : IsCopyNumberMinimizer edges leaves labels labels ∧
    IsDeltaMinimizer edges leaves labels (deltaMap ∘ labels) := by
  have h : IsCopyNumberMinimizer edges leaves labels labels := by
    refine ⟨fun _ _ ↦ rfl, ?_⟩
    intro p hp
    have hp0 := hp 0 (by decide)
    have hp2 := hp 2 (by decide)
    have he : ((1, 0) : Fin 3 × Fin 3) ∉ ({(1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
    rw [copyNumberCost_labels, copyNumberCost, edges, Finset.sum_insert he, Finset.sum_singleton,
      hp0, hp2]
    have hd := (zcntDist_closed_form.2.2.2.2.2.2.2.2.2 (![2] : Fin 1 → ℤ) ![4]).1.2
      ⟨p 1, rfl⟩
    rw [leafDistance] at hd
    change (2 : ℤ) ≤ (zcntDist (p 1) ![2] : ℤ) + (zcntDist (p 1) ![4] : ℤ)
    exact_mod_cast hd
  exact ⟨h, (isDeltaMinimizer_map_iff edges leaves labels labels).2 h⟩

/-- Keeping both leaves correct does not make an unbalanced root feasible. -/
example : ¬ IsFeasibleDelta leaves labels
    (fun v ↦ if v = 1 then ![1, 1] else deltaMap (labels v)) := by
  intro h
  have hroot := h.1 1
  norm_num [Fin.sum_univ_succ] at hroot

/-- Balanced zero labels at every vertex fail the prescribed label at leaf `2`. -/
example : ¬ IsFeasibleDelta leaves labels (fun _ _ ↦ 0) := by
  intro h
  have hleaf := congrFun (h.2 2 (by decide)) (0 : Fin 2)
  have hd : deltaMap (labels 2) 0 = 2 := by decide
  rw [hd] at hleaf
  norm_num at hleaf

end DomainsTest.Biology.CancerGenomics.ZeroAgnosticSmallParsimony
