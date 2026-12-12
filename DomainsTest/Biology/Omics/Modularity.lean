/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.Modularity
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the modularity of a cell-graph partition

Two cells joined by one edge of weight one: putting both in one cluster gives modularity `1/2`
at resolution one, and separating them gives `-1/2`.
-/

open WantedExt.Biology.ModularityWanted

/-- The adjacency matrix of two cells joined by an edge of weight one. -/
def edgeAdjacency : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1

lemma edgeAdjacency_nonneg (i j : Fin 2) : 0 ≤ edgeAdjacency i j := by
  unfold edgeAdjacency; split_ifs <;> norm_num

lemma edgeAdjacency_symm (i j : Fin 2) : edgeAdjacency i j = edgeAdjacency j i := by
  unfold edgeAdjacency; split_ifs with h₁ h₂ h₂ <;> simp_all [eq_comm]

lemma edgeAdjacency_total : 0 < ∑ i, ∑ j, edgeAdjacency i j := by
  simp [edgeAdjacency, Fin.sum_univ_two]

-- One cluster: `Q = (1/2) * (2 - 4/2) + ... = 1/2`.
example :
    (modularity 2 edgeAdjacency edgeAdjacency_nonneg edgeAdjacency_symm edgeAdjacency_total
      (fun _ => (0 : ℕ)) 1 one_pos).1 = 1 / 2 := by
  rw [(modularity 2 edgeAdjacency edgeAdjacency_nonneg edgeAdjacency_symm edgeAdjacency_total
      (fun _ => (0 : ℕ)) 1 one_pos).2]
  simp [edgeAdjacency, Fin.sum_univ_two]
  norm_num

-- Two singleton clusters: `Q = -1/2`.
example :
    (modularity 2 edgeAdjacency edgeAdjacency_nonneg edgeAdjacency_symm edgeAdjacency_total
      (fun i => i) 1 one_pos).1 = -1 / 2 := by
  rw [(modularity 2 edgeAdjacency edgeAdjacency_nonneg edgeAdjacency_symm edgeAdjacency_total
      (fun i => i) 1 one_pos).2]
  simp [edgeAdjacency, Fin.sum_univ_two]
  norm_num
