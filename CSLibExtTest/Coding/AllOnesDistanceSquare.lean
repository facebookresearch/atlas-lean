/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.AllOnesDistanceSquare

/-! # Target distance versus minimum distance in a three-bit code -/

namespace Cslib.CodingTheory.LinearCodeTests.AllOnesSquare

open LinearCode

private abbrev F := ZMod 2
private def enc : F →ₗ[F] (Fin 3 → F) :=
  (LinearMap.id : F →ₗ[F] F).smulRight ![1, 0, 0]
private abbrev C := enc.range
private def W (z : Fin 3 × Fin 3) : F := if z.2 = 0 then 1 else enc 1 z.1

-- The code is {000,100}. It has minimum distance one but distance two to the target 111.
private lemma target_distance : (⨅ u : C, hammingDist u.val 1) = 2 := by
  apply le_antisymm
  · exact (ciInf_le' _ (⟨enc 1, 1, rfl⟩ : C)).trans (by decide)
  · apply le_ciInf
    rintro ⟨_, a, rfl⟩
    exact (show ∀ b : F, 2 ≤ hammingDist (enc b) 1 by decide) a

example : minDist C = 1 := by
  refine le_antisymm ((minDist_le (C := C) ⟨1, rfl⟩ C.zero_mem ?_).trans ?_) (one_le_minDist C)
  · exact (by decide : enc 1 ≠ 0)
  · change (hammingDist (enc 1) 0 : ℕ∞) ≤ 1
    decide

-- The matrix rows are 111, 100, 100. It is a word in the new code and realizes the minimum four.
example : W ∈ allOnesSquare C ∧ hammingDist W 1 = 4 ∧
    (⨅ v : allOnesSquare C, hammingDist v.val 1) = 4 := by
  let w : C := ⟨enc 1, 1, rfl⟩
  let v (j : Fin 3) : C := if j = 0 then 0 else w
  refine ⟨⟨(w, v), ?_⟩, by decide, ?_⟩
  · change (fun z : Fin 3 × Fin 3 ↦ (enc 1) z.2 + (v z.2).val z.1) = W
    decide +revert
  · rw [distance_to_ones_allOnesSquare, target_distance]
    decide

-- If the original code already contains the all-ones word, the squared target distance is zero.
example : (⨅ v : allOnesSquare (⊤ : LinearCode F (Fin 3)), hammingDist v.val 1) = 0 := by
  rw [distance_to_ones_allOnesSquare]
  have h : (⨅ v : (⊤ : LinearCode F (Fin 3)), hammingDist v.val 1) = 0 :=
    Nat.le_zero.mp ((ciInf_le' _ (⟨1, Submodule.mem_top⟩ : (⊤ : LinearCode F (Fin 3)))).trans
      (by simp))
  simp [h]

end Cslib.CodingTheory.LinearCodeTests.AllOnesSquare
