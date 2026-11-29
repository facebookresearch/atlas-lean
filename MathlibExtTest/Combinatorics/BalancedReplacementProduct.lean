/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BalancedReplacementProduct
public import MathlibExtTest.Combinatorics.RotationMap

import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MathlibExtTest.Combinatorics.RotationMap

namespace MathlibExtTest.Combinatorics.BalancedReplacementProduct

/-- Two parallel edges between the two labels of the outer graph, with swapped return labels. -/
private def cloud : RotationMap Bool Bool where
  rot p := (!p.1, !p.2)
  rot_rot p := by simp

-- An internal edge changes the port and the return label but not the cloud.
example : (cycle5.balancedReplacement cloud).rot ((0, false), .inl false) =
    ((0, true), .inl true) := by decide

-- Both external labels follow the same edge, which changes both coordinates of the vertex.
example : (cycle5.balancedReplacement cloud).rot ((0, false), .inr false) =
    ((1, true), .inr false) := by decide

example : (cycle5.balancedReplacement cloud).rot ((0, false), .inr true) =
    ((1, true), .inr true) := by decide

-- Compute each of the two weights directly from the four edge labels.
example :
    ((cycle5.balancedReplacement cloud).adjMatrix *ᵥ fun p => if p = (0, true) then 1 else 0)
      (0, false) / (Fintype.card (Bool ⊕ Bool) : ℝ) = 1 / 2 := by
  rw [adjMatrix_mulVec_apply, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_bool]
  change ((1 + 1) + (0 + 0)) / 4 = (1 : ℝ) / 2
  norm_num

example :
    ((cycle5.balancedReplacement cloud).adjMatrix *ᵥ fun p => if p = (1, true) then 1 else 0)
      (0, false) / (Fintype.card (Bool ⊕ Bool) : ℝ) = 1 / 2 := by
  rw [adjMatrix_mulVec_apply, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_bool]
  change ((0 + 0) + (1 + 1)) / 4 = (1 : ℝ) / 2
  norm_num

-- With no inner labels there are no edges, including no copies of the outer edge.
private def noLabels : RotationMap Bool PEmpty where
  rot := id
  rot_rot _ := rfl

example (f : Fin 5 × Bool → ℝ) :
    ((cycle5.balancedReplacement noLabels).adjMatrix *ᵥ f) (0, false) = 0 := by
  rw [adjMatrix_mulVec_apply]
  simp

-- A client can rewrite the normalized product action without splitting the labels.
example (f : Fin 5 × Bool → ℝ) :
    ((cycle5.balancedReplacement cloud).adjMatrix *ᵥ f) (0, false) / 4 =
      (((cloud.adjMatrix *ᵥ fun k => f (0, k)) false) / 2 + f (1, true)) / 2 := by
  exact balancedReplacement_normalized_mulVec_apply cycle5 cloud f 0 false

end MathlibExtTest.Combinatorics.BalancedReplacementProduct
