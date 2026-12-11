/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumLikelihoodRankingDefs
import Mathlib.Data.Fintype.Perm

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodRanking

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MaximumLikelihoodRankingInstance) :
    maximumLikelihoodRankingDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumLikelihoodRankingFeasible i := by
  simp [maximumLikelihoodRankingDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MaximumLikelihoodRankingInstance

/-- Two items, the first preferred by `1`. -/
private abbrev pair : Inst := (2, [[(0, 0), (1, 0)], [(0, 1), (0, 0)]], 1)

/-- Three items in a cycle of preferences of weight `2`. -/
private abbrev cyc : Inst :=
  (3, [[(0, 0), (2, 0), (0, 2)], [(0, 2), (0, 0), (2, 0)], [(2, 0), (0, 2), (0, 0)]], 1)

/-- Entries read the difference of the stored pair. -/
example : entry pair 0 1 = 1 ∧ entry pair 1 0 = -1 := by decide

/-- The identity ranking of the pair has no negative entry above the diagonal: accepted. -/
example : maximumLikelihoodRankingDec (bitEncode pair) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 1, by decide⟩

/-- The reversed ranking of the pair costs `1`. -/
example : ∑ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2),
    min ((matrix pair).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) p.1 p.2) 0 = -1 := by decide

/-- Every ranking of the preference cycle goes against some preference of weight `2`. -/
private theorem cyc_infeasible : ¬ MaximumLikelihoodRankingFeasible cyc := by
  rintro ⟨π, h⟩
  revert π
  decide

/-- The decision problem rejects the well-formed preference cycle with `B = 1`. -/
example : WellFormed cyc ∧ maximumLikelihoodRankingDec (bitEncode cyc) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases h : maximumLikelihoodRankingDec (bitEncode cyc)
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 cyc_infeasible

/-- The bound must be positive, although `B = 0` is met by the identity ranking of the pair. -/
example : MaximumLikelihoodRankingFeasible ((2, [[(0, 0), (1, 0)], [(0, 1), (0, 0)]], 0)) ∧
    ¬ WellFormed ((2, [[(0, 0), (1, 0)], [(0, 1), (0, 0)]], 0) : Inst) :=
  ⟨⟨1, by decide⟩, by unfold WellFormed; decide⟩

/-- A matrix that is not skew-symmetric is malformed. -/
example : ¬ WellFormed ((2, [[(0, 0), (1, 0)], [(1, 0), (0, 0)]], 1) : Inst) := by
  unfold WellFormed; decide

/-- A ragged matrix is malformed. -/
example : ¬ WellFormed ((2, [[(0, 0), (1, 0)], [(0, 1)]], 1) : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumLikelihoodRankingDec [true] = false := by
  have h : bitDecode (α := MaximumLikelihoodRankingInstance) [true] = none := rfl
  simp [maximumLikelihoodRankingDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodRanking
