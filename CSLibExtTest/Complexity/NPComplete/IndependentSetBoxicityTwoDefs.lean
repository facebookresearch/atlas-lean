/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetBoxicityTwoDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBoxicityTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : IndependentSetBoxicityTwoInstance) :
    independentSetBoxicityTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ IndependentSetBoxicityTwoFeasible i := by
  simp [independentSetBoxicityTwoDec, bitDecode_bitEncode]

/-- The edge on two vertices is the intersection graph of the unit squares `[0, 1]²` and
`[1, 2] × [0, 1]`, which touch along `x = 1`. -/
private theorem edge_boxes :
    BoxicityTwo.BoxicityTwoFeasible ((2, [(0, 1)]) : BoxicityTwo.BoxicityTwoInstance) := by
  refine ⟨fun v => if (v : ℕ) = 0 then (0, 0) else (1, 0),
    fun v => if (v : ℕ) = 0 then (1, 1) else (2, 1), fun v => ?_, fun u v huv => ?_⟩
  · fin_cases v <;> simp [Prod.mk_le_mk]
  · have hadj : (BoxicityTwo.Graph ((2, [(0, 1)]) : BoxicityTwo.BoxicityTwoInstance)).Adj u v := by
      simp only [BoxicityTwo.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      revert u v
      decide
    refine iff_of_true hadj ⟨(1, 0), ?_, ?_⟩ <;>
      (fin_cases u <;> fin_cases v <;> simp_all [Set.mem_Icc, Prod.mk_le_mk])

/-- Two isolated vertices are the intersection graph of the disjoint points `(0, 0)` and
`(1, 1)`. -/
private theorem pair_boxes :
    BoxicityTwo.BoxicityTwoFeasible ((2, []) : BoxicityTwo.BoxicityTwoInstance) := by
  refine ⟨fun v => if (v : ℕ) = 0 then (0, 0) else (1, 1),
    fun v => if (v : ℕ) = 0 then (0, 0) else (1, 1), fun v => le_rfl, fun u v huv => ?_⟩
  refine iff_of_false (by simp [BoxicityTwo.Graph, Cslib.Complexity.Karp.edgeGraph]) ?_
  rintro ⟨p, hu, hv⟩
  simp only [Set.mem_Icc, Prod.le_def] at hu hv
  fin_cases u <;> fin_cases v <;> simp_all <;> linarith

/-- Two isolated vertices form an independent set of size `2`. -/
example : independentSetBoxicityTwoDec (bitEncode ((2, [], 2) :
    IndependentSetBoxicityTwoInstance)) = true := by
  have hw : WellFormed ((2, [], 2) : IndependentSetBoxicityTwoInstance) :=
    ⟨by unfold BoxicityTwo.WellFormed; decide, pair_boxes, by decide, by decide⟩
  have hf : IndependentSetBoxicityTwoFeasible ((2, [], 2) : IndependentSetBoxicityTwoInstance) :=
    ⟨Finset.univ, by simp, fun u _ v _ _ h => by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩
  simp [independentSetBoxicityTwoDec, bitDecode_bitEncode, hw, hf]

/-- Both vertices of an edge are adjacent, so it has no independent set of size `2`. -/
private theorem edge_infeasible :
    ¬ IndependentSetBoxicityTwoFeasible ((2, [(0, 1)], 2) : IndependentSetBoxicityTwoInstance) := by
  rintro ⟨s, hs, hind⟩
  obtain rfl : s = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _)
    (by simpa using hs))
  exact hind (Finset.mem_coe.mpr (Finset.mem_univ 0)) (Finset.mem_coe.mpr (Finset.mem_univ 1))
    (by decide) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])

/-- The decision problem rejects the well-formed edge with target `2`. -/
example : WellFormed ((2, [(0, 1)], 2) : IndependentSetBoxicityTwoInstance) ∧
    independentSetBoxicityTwoDec (bitEncode ((2, [(0, 1)], 2) :
      IndependentSetBoxicityTwoInstance)) = false :=
  ⟨⟨by unfold BoxicityTwo.WellFormed; decide, edge_boxes, by decide, by decide⟩,
    by simp [independentSetBoxicityTwoDec, bitDecode_bitEncode, edge_infeasible]⟩

/-- Target `0` is met by the empty set, but well-formedness requires `0 < K`. -/
example : IndependentSetBoxicityTwoFeasible ((2, [], 0) : IndependentSetBoxicityTwoInstance) ∧
    ¬ WellFormed ((2, [], 0) : IndependentSetBoxicityTwoInstance) :=
  ⟨⟨∅, by simp, by simp⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- Malformed: a target above the number of vertices. -/
example : ¬ WellFormed ((2, [], 3) : IndependentSetBoxicityTwoInstance) :=
  fun h => absurd h.2.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : independentSetBoxicityTwoDec [true] = false := by
  have h : bitDecode (α := IndependentSetBoxicityTwoInstance) [true] = none := rfl
  simp [independentSetBoxicityTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBoxicityTwo
