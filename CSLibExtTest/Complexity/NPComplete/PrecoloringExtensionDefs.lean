/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecoloringExtensionDefs

namespace MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PrecoloringExtensionInstance) :
    precoloringExtensionDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecoloringExtensionFeasible i := by
  simp [precoloringExtensionDec, bitDecode_bitEncode]

/-- The edge `0 - 1` with vertex `0` precolored `0` and vertex `1` free, two colors: giving
vertex `1` the color `1` extends the precoloring, so it is accepted. -/
example : precoloringExtensionDec
    (bitEncode ((2, [(0, 1)], [1, 0], 2) : PrecoloringExtensionInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], [1, 0], 2) : PrecoloringExtensionInstance) := by
    unfold WellFormed; decide
  have hf : PrecoloringExtensionFeasible ((2, [(0, 1)], [1, 0], 2) :
      PrecoloringExtensionInstance) := ⟨[0, 1], by decide⟩
  simp [precoloringExtensionDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` with its ends precolored `0` and `1` and two colors: the middle vertex
must avoid both, so the well-formed instance is rejected, although the path alone is
2-colorable. -/
example : WellFormed ((3, [(0, 1), (1, 2)], [1, 0, 2], 2) : PrecoloringExtensionInstance) ∧
    precoloringExtensionDec
      (bitEncode ((3, [(0, 1), (1, 2)], [1, 0, 2], 2) : PrecoloringExtensionInstance)) =
        false := by
  have hf : ¬ PrecoloringExtensionFeasible ((3, [(0, 1), (1, 2)], [1, 0, 2], 2) :
      PrecoloringExtensionInstance) := by
    rintro ⟨χ, -, hk, hp, he⟩
    have h0 := hp 0 (by decide) (by decide)
    have h2 := hp 2 (by decide) (by decide)
    have h1 := hk 1 (by decide)
    have e01 := he (0, 1) (by simp)
    have e12 := he (1, 2) (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h2 h1 e01 e12
    omega
  exact ⟨by unfold WellFormed; decide, by simp [precoloringExtensionDec, bitDecode_bitEncode, hf]⟩

/-- Without the precoloring the same path is 2-colorable, so the precolored entries, not the
graph, make the previous instance infeasible. -/
example : PrecoloringExtensionFeasible ((3, [(0, 1), (1, 2)], [0, 0, 0], 2) :
    PrecoloringExtensionInstance) := ⟨[0, 1, 0], by decide⟩

/-- A precolor names a color: entry `3` is color `2`, which three colors allow but two do not. -/
example : PrecoloringExtensionFeasible ((1, [], [3], 3) : PrecoloringExtensionInstance) ∧
    ¬ PrecoloringExtensionFeasible ((1, [], [3], 2) : PrecoloringExtensionInstance) := by
  refine ⟨⟨[2], by decide⟩, ?_⟩
  rintro ⟨χ, -, hk, hp, -⟩
  have := hp 0 (by decide) (by decide)
  have := hk 0 (by decide)
  simp only [List.getD_cons_zero] at *
  omega

/-- A precoloring shorter than the vertex count is malformed, although entries past its end
read as uncolored and the instance is feasible. -/
example : PrecoloringExtensionFeasible ((2, [(0, 1)], [1], 2) : PrecoloringExtensionInstance) ∧
    precoloringExtensionDec
      (bitEncode ((2, [(0, 1)], [1], 2) : PrecoloringExtensionInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], [1], 2) : PrecoloringExtensionInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[0, 1], by decide⟩, by simp [precoloringExtensionDec, bitDecode_bitEncode, hw]⟩

/-- A reversed copy of an edge is malformed, although the coloring `0, 1` respects both
copies. -/
example : PrecoloringExtensionFeasible
      ((2, [(0, 1), (1, 0)], [0, 0], 2) : PrecoloringExtensionInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], [0, 0], 2) : PrecoloringExtensionInstance) :=
  ⟨⟨[0, 1], by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : precoloringExtensionDec [true] = false := by
  have h : bitDecode (α := PrecoloringExtensionInstance) [true] = none := rfl
  simp [precoloringExtensionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension
