/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
set_option synthInstance.maxSize 4096 in
/-- The 4-cycle `0 - 1 - 2 - 3 - 0` is not a split graph: a clique of it has at most two
vertices, which are adjacent, and the two others are then adjacent too. -/
private theorem c4_not_split :
    ¬ DominatingSetSplitGraphs.IsSplitGraph
      (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]) := by
  rintro ⟨C, hc, hi⟩
  have hadj : ∀ u v : Fin 4, (Cslib.Complexity.Karp.edgeGraph 4
      [(0, 1), (1, 2), (2, 3), (0, 3)]).Adj u v ↔ u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  have hc' : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)])) :=
    fun u hu v hv huv => (hadj u v).1 (hc hu hv huv)
  have hi' : ∀ u ∉ C, ∀ v ∉ C, u ≠ v → ¬ (u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)])) :=
    fun u hu v hv huv h => hi (by simpa using hu) (by simpa using hv) huv ((hadj u v).2 h)
  clear hc hi hadj
  revert hc' hi'
  revert C
  decide

/-- The star with center `0` and leaves `1, 2, 3`, with the bound `K`. -/
private abbrev star (K : ℕ) : DominatingSet.DominatingSetInstance :=
  (4, [(0, 1), (0, 2), (0, 3)], K)

/-- The star is a split graph: the clique `{0}` and the independent leaves. -/
private theorem star_split : DominatingSetSplitGraphs.IsSplitGraph (DominatingSet.Graph (star 0)) := by
  refine ⟨{0}, by simp, ?_⟩
  intro x hx y hy hxy hadj
  simp only [Finset.coe_compl, Finset.coe_singleton, Set.mem_compl_iff,
    Set.mem_singleton_iff] at hx hy
  revert hadj
  show ¬ (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3)]).Adj x y
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert x y
  decide

/-- The center dominates the star: accepted with the bound `1`. -/
example : dominatingSetSplitGraphsDec (bitEncode (star 1)) = true := by
  have hw : WellFormed (star 1) :=
    ⟨by unfold DominatingSet.WellFormed; decide, star_split, by decide, by decide⟩
  have hf : DominatingSet.DominatingSetFeasible (star 1) := by
    refine ⟨{0}, by decide, fun v => ?_⟩
    by_cases hv : v = 0
    · exact Or.inl (by simp [hv])
    · refine Or.inr ⟨0, by simp, ?_⟩
      show (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3)]).Adj 0 v
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      revert v
      decide
  simp [dominatingSetSplitGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The 4-cycle is not a split graph, so it is malformed. -/
example :
    ¬ WellFormed ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2) : DominatingSet.DominatingSetInstance) :=
  fun h => c4_not_split h.2.1

/-- The bound must satisfy `0 < K ≤ n`. -/
example : ¬ WellFormed (star 0) ∧ ¬ WellFormed (star 5) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : dominatingSetSplitGraphsDec [true] = false := by
  have h : bitDecode (α := DominatingSet.DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetSplitGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs
