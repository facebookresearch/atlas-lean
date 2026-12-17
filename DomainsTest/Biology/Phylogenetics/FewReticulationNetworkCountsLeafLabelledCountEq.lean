/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsLeafLabelledCountEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for the leaf-labelled counts of tree-child and normal networks: the relation multiplied
out over the naturals, and its instance with one reticulation and three leaves, on seven vertices,
where the source's value $\tilde T_{1,3} = 21$ becomes $T_{1,7} = 17640$. -/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsLeafLabelledCountEq

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

/-- The relation multiplied out: `(2ℓ + 2k - 1)!` times a leaf-labelled count is `ℓ!` times the
vertex-labelled count. -/
example (k ℓ : ℕ) :
    leafLabelledTreeChildCount k ℓ * (2 * ℓ + 2 * k - 1).factorial =
        ℓ.factorial * vertexLabelledTreeChildCount k (2 * ℓ + 2 * k - 1) ∧
      leafLabelledNormalCount k ℓ * (2 * ℓ + 2 * k - 1).factorial =
        ℓ.factorial * vertexLabelledNormalCount k (2 * ℓ + 2 * k - 1) := by
  obtain ⟨hT, hN⟩ := leafLabelledCount_eq k ℓ
  have h : ((2 * ℓ + 2 * k - 1).factorial : ℚ) ≠ 0 := by positivity
  constructor
  · have : (leafLabelledTreeChildCount k ℓ : ℚ) * (2 * ℓ + 2 * k - 1).factorial =
        ℓ.factorial * vertexLabelledTreeChildCount k (2 * ℓ + 2 * k - 1) := by
      rw [hT]
      field_simp
    exact_mod_cast this
  · have : (leafLabelledNormalCount k ℓ : ℚ) * (2 * ℓ + 2 * k - 1).factorial =
        ℓ.factorial * vertexLabelledNormalCount k (2 * ℓ + 2 * k - 1) := by
      rw [hN]
      field_simp
    exact_mod_cast this

/-- With one reticulation and three leaves the networks have `2 * 3 + 2 * 1 - 1 = 7` vertices,
and `7! / 3! = 840`. -/
example : vertexLabelledTreeChildCount 1 7 = 840 * leafLabelledTreeChildCount 1 3 ∧
    vertexLabelledNormalCount 1 7 = 840 * leafLabelledNormalCount 1 3 := by
  obtain ⟨hT, hN⟩ := leafLabelledCount_eq 1 3
  norm_num [Nat.factorial] at hT hN
  constructor
  · have : (vertexLabelledTreeChildCount 1 7 : ℚ) = 840 * leafLabelledTreeChildCount 1 3 := by
      rw [hT]
      ring
    exact_mod_cast this
  · have : (vertexLabelledNormalCount 1 7 : ℚ) = 840 * leafLabelledNormalCount 1 3 := by
      rw [hN]
      ring
    exact_mod_cast this

/-- The source's value $\tilde T_{1,3} = 21$ is the vertex-labelled count $T_{1,7} = 17640$. -/
example : leafLabelledTreeChildCount 1 3 = 21 ↔ vertexLabelledTreeChildCount 1 7 = 17640 := by
  have hT := (leafLabelledCount_eq 1 3).1
  norm_num [Nat.factorial] at hT
  have : (vertexLabelledTreeChildCount 1 7 : ℚ) = 840 * leafLabelledTreeChildCount 1 3 := by
    rw [hT]
    ring
  have h : vertexLabelledTreeChildCount 1 7 = 840 * leafLabelledTreeChildCount 1 3 := by
    exact_mod_cast this
  omega

end DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsLeafLabelledCountEq
