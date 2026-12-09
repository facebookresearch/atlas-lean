/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFourDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet
  (ConnectedDominatingSetInstance Graph ConnectedDominatingSetFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ConnectedDominatingSetInstance) :
    connectedDominatingSetPlanarMaxDegreeFourDec (bitEncode i) = true ↔ WellFormed i ∧ ConnectedDominatingSetFeasible i := by
  simp [connectedDominatingSetPlanarMaxDegreeFourDec, bitDecode_bitEncode]

/-- A single vertex dominates itself, and the subgraph it induces is connected. -/
private theorem feasible_one (es : List (ℕ × ℕ)) (K : ℕ) (hK : 1 ≤ K) :
    ConnectedDominatingSetFeasible ((1, es, K) : ConnectedDominatingSetInstance) := by
  have : Nonempty (↑(Finset.univ : Finset (Fin 1)) : Set (Fin 1)) := ⟨⟨0, by simp⟩⟩
  exact ⟨Finset.univ, by simpa using hK, fun v => Or.inl (Finset.mem_univ v),
    ⟨fun u v => by rw [Subsingleton.elim u v]⟩⟩
/-- A graph without edges is planar, with its vertices on the x-axis. -/
private theorem isPlanar_nil (n K : ℕ) :
    (Graph ((n, [], K) : ConnectedDominatingSetInstance)).IsPlanar :=
  Or.inr ⟨fun v => ((v : ℝ), 0), fun a b h => Fin.ext (by simpa using congrArg Prod.fst h),
    fun v w h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h,
    fun v w x y h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩

open Classical in
/-- A graph without edges has every degree `0`. -/
private theorem degree_nil (n K : ℕ) (v : Fin n) :
    (Graph ((n, [], K) : ConnectedDominatingSetInstance)).degree v = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hw)

/-- A single vertex is a connected dominating set of size `1`. -/
example :
    connectedDominatingSetPlanarMaxDegreeFourDec
        (bitEncode ((1, [], 1) : ConnectedDominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold ConnectedDominatingSet.WellFormed; decide, by decide, by decide,
    isPlanar_nil _ _, fun v => by rw [degree_nil]; omega⟩, feasible_one _ _ le_rfl⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
private theorem infeasible_two : ¬ ConnectedDominatingSetFeasible
    ((2, [], 1) : ConnectedDominatingSetInstance) := by
  rintro ⟨S, hS, hdom, -⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    WellFormed ((2, [], 1) : ConnectedDominatingSetInstance) ∧
      connectedDominatingSetPlanarMaxDegreeFourDec
        (bitEncode ((2, [], 1) : ConnectedDominatingSetInstance)) = false :=
  ⟨⟨by unfold ConnectedDominatingSet.WellFormed; decide, by decide, by decide, isPlanar_nil _ _,
    fun v => by rw [degree_nil]; omega⟩,
    by simp [connectedDominatingSetPlanarMaxDegreeFourDec, bitDecode_bitEncode, infeasible_two]⟩

/-- The bound `0` is malformed. -/
example : ¬ WellFormed ((1, [], 0) : ConnectedDominatingSetInstance) :=
  fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : connectedDominatingSetPlanarMaxDegreeFourDec [true] = false := by
  have h : bitDecode (α := ConnectedDominatingSetInstance) [true] = none := rfl
  simp [connectedDominatingSetPlanarMaxDegreeFourDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetPlanarMaxDegreeFour
