/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutIntoBoundedSetsDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumCutIntoBoundedSetsInstance) :
    minimumCutIntoBoundedSetsDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCutIntoBoundedSetsFeasible i := by
  simp [minimumCutIntoBoundedSetsDec, bitDecode_bitEncode]

/-- The edge `0 - 1` of weight `w`, terminals `0` and `1`, size bound `B` and weight bound `K`. -/
private abbrev edge (w B K : ℕ) : MinimumCutIntoBoundedSetsInstance := (2, [(0, 1, w)], 0, 1, B, K)

/-- The side `{0}` separates the terminals, has one vertex on each side, and is crossed by the
edge of weight `1`: the decision problem accepts. -/
example : minimumCutIntoBoundedSetsDec (bitEncode (edge 1 1 1)) = true := by
  have hw : WellFormed (edge 1 1 1) := by unfold WellFormed; decide
  have hf : MinimumCutIntoBoundedSetsFeasible (edge 1 1 1) :=
    ⟨{0}, by decide, by decide, by decide, by decide, by decide, by decide⟩
  simp [minimumCutIntoBoundedSetsDec, bitDecode_bitEncode, hw, hf]

/-- The only side separating the terminals is `{0}`, crossed by weight `2`: the well-formed
bound `1` is rejected. -/
example : WellFormed (edge 2 1 1) ∧
    minimumCutIntoBoundedSetsDec (bitEncode (edge 2 1 1)) = false := by
  have h : ¬ MinimumCutIntoBoundedSetsFeasible (edge 2 1 1) := by
    rintro ⟨V₁, hsub, hs, ht, -, -, hw⟩
    have hsub' : V₁ ⊆ Finset.range 2 := hsub
    have hs' : (0 : ℕ) ∈ V₁ := hs
    have ht' : (1 : ℕ) ∉ V₁ := ht
    have hV : V₁ = {0} := by
      ext v
      simp only [Finset.mem_singleton]
      constructor
      · intro hv
        have := Finset.mem_range.mp (hsub' hv)
        have : v ≠ 1 := fun e => ht' (e ▸ hv)
        omega
      · rintro rfl
        exact hs'
    subst hV
    revert hw
    decide
  exact ⟨by unfold WellFormed; decide, by
    simp [minimumCutIntoBoundedSetsDec, bitDecode_bitEncode, h]⟩

/-- Equal terminals are well formed but can never be separated. -/
example : WellFormed ((2, [(0, 1, 1)], 0, 0, 2, 1) : MinimumCutIntoBoundedSetsInstance) ∧
    ¬ MinimumCutIntoBoundedSetsFeasible
      ((2, [(0, 1, 1)], 0, 0, 2, 1) : MinimumCutIntoBoundedSetsInstance) :=
  ⟨by unfold WellFormed; decide, fun ⟨_, _, hs, ht, _⟩ => ht hs⟩

/-- The path `0 - 1 - 2` with unit weights, terminals `0` and `2`, size bound `1` and weight
bound `5`. -/
private abbrev path : MinimumCutIntoBoundedSetsInstance := (3, [(0, 1, 1), (1, 2, 1)], 0, 2, 1, 5)

/-- Both sides must have at most `B` vertices: three vertices do not fit into two sides of one
vertex, however small the cut. -/
example : WellFormed path ∧ ¬ MinimumCutIntoBoundedSetsFeasible path := by
  refine ⟨by unfold WellFormed; decide, fun ⟨V₁, hsub, _, _, h1, h2, _⟩ => ?_⟩
  have := Finset.card_sdiff_add_card_eq_card hsub
  simp only [Finset.card_range] at this h1 h2
  omega

/-- Edge weights must be positive: a weight-`0` edge is cut for free, but it is malformed. -/
example : MinimumCutIntoBoundedSetsFeasible (edge 0 1 1) ∧ ¬ WellFormed (edge 0 1 1) :=
  ⟨⟨{0}, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by unfold WellFormed; decide⟩

/-- The weight bound must be positive: with no edge the bound `0` is met, but it is
malformed. -/
example : MinimumCutIntoBoundedSetsFeasible
      ((2, [], 0, 1, 1, 0) : MinimumCutIntoBoundedSetsInstance) ∧
    ¬ WellFormed ((2, [], 0, 1, 1, 0) : MinimumCutIntoBoundedSetsInstance) :=
  ⟨⟨{0}, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumCutIntoBoundedSetsDec [true] = false := by
  have h : bitDecode (α := MinimumCutIntoBoundedSetsInstance) [true] = none := rfl
  simp [minimumCutIntoBoundedSetsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets
