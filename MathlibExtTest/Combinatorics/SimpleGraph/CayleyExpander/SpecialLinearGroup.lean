/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.CayleyExpander.SpecialLinearGroup

@[expose] public section

/-!
# Tests for the spectral gap of the elementary generators of `SL₃(ZMod p)`

The twelve elementary labels, the uniform gap at `p = 5`, and the repair of identity labels.
-/

open MathlibExt.Combinatorics.CayleyExpander

namespace MathlibExtTest.Combinatorics.SimpleGraph.CayleyExpander.SpecialLinearGroup

/-- There are twelve elementary labels. -/
example : Fintype.card ElementaryLabel = 12 :=
  card_elementaryLabel

local instance : Fact (Nat.Prime 5) :=
  ⟨Nat.prime_five⟩

/-- The uniform gap at `p = 5`. -/
example : (elementaryFamily 5).HasBound (12 - elementarySpectralGap) :=
  hasBound_elementaryFamily

/-- The gap is positive. -/
example : 0 < elementarySpectralGap :=
  elementarySpectralGap_pos

/-- Repairing the identity labels (there are none here) gives a family without identity labels. -/
example : (((elementaryFamily 5).transfer (Fintype.equivFin ElementaryLabel)).repair
    (Matrix.SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 1 by decide) 1)).NeOne := by
  refine SymmFamily.neOne_repair _ fun h => ?_
  have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) (ZMod 5) =>
    (A : Matrix (Fin 3) (Fin 3) (ZMod 5)) 0 1) h
  simp [Matrix.SpecialLinearGroup.transvection_coe] at this

end MathlibExtTest.Combinatorics.SimpleGraph.CayleyExpander.SpecialLinearGroup

end
