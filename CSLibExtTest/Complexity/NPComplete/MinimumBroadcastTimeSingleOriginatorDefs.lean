/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginatorDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator

open MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime
  (MinimumBroadcastTimeInstance MinimumBroadcastTimeFeasible BroadcastStep baseSet Graph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MinimumBroadcastTimeInstance) :
    minimumBroadcastTimeSingleOriginatorDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumBroadcastTimeFeasible i := by
  simp [minimumBroadcastTimeSingleOriginatorDec, bitDecode_bitEncode]

/-- On the edge `0 - 1`, vertex `0` informs vertex `1` in one step. -/
private theorem edge_feasible (V₀ : List ℕ) (h0 : 0 ∈ V₀) (h1 : 1 ∉ V₀) :
    MinimumBroadcastTimeFeasible (2, [(0, 1)], V₀, 1) := by
  refine ⟨fun j => if j = 0 then baseSet (2, [(0, 1)], V₀, 1) else Set.univ,
    fun _ => {s(0, 1)}, by simp, by simp, fun j hj hjK => ?_⟩
  obtain rfl : j = 1 := le_antisymm hjK hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Set.singleton_subset_iff.mpr (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · rintro e rfl
    exact ⟨0, 1, rfl, by simp [baseSet, h0], by simp [baseSet, h1]⟩
  · rintro e rfl e' rfl h
    exact absurd rfl h
  · ext v
    simp only [Nat.sub_self, ↓reduceIte, one_ne_zero, Set.mem_univ, true_iff]
    fin_cases v
    · exact Or.inl (by simp [baseSet, h0])
    · exact Or.inr ⟨0, rfl⟩

/-- The edge `0 - 1`, vertex `0` the single originator, and one time step. -/
private abbrev yes : MinimumBroadcastTimeInstance := (2, [(0, 1)], [0], 1)

/-- The single-edge instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by
  unfold WellFormed MinimumBroadcastTime.WellFormed; decide

/-- The single-edge instance is accepted. -/
example : minimumBroadcastTimeSingleOriginatorDec (bitEncode yes) = true := by
  simp [minimumBroadcastTimeSingleOriginatorDec, bitDecode_bitEncode, yes_wellFormed,
    edge_feasible [0] (by simp) (by simp)]

/-- The path `0 - 1 - 2`, vertex `0` the single originator, and one time step. -/
private abbrev no : MinimumBroadcastTimeInstance := (3, [(0, 1), (1, 2)], [0], 1)

/-- In one step vertex `0` informs only its neighbour `1`, never vertex `2`. -/
private theorem no_not_feasible : ¬ MinimumBroadcastTimeFeasible no := by
  rintro ⟨V, E, h0, hK, hstep⟩
  obtain ⟨hsub, hone, -, hV⟩ := hstep 1 le_rfl le_rfl
  have h2 : (⟨2, by decide⟩ : Fin 3) ∈ V 1 := by rw [hK]; trivial
  rw [hV, Nat.sub_self, h0] at h2
  rw [Nat.sub_self, h0] at hone
  rcases h2 with h | ⟨u, hu⟩
  · simp [baseSet] at h
  · obtain ⟨a, b, hab, ha, -⟩ := hone _ hu
    have hadj := hsub hu
    fin_cases a <;> simp [baseSet] at ha
    fin_cases u <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The path instance is well formed but rejected. -/
example : WellFormed no ∧ minimumBroadcastTimeSingleOriginatorDec (bitEncode no) = false :=
  ⟨by unfold WellFormed MinimumBroadcastTime.WellFormed; decide, by
    simp [minimumBroadcastTimeSingleOriginatorDec, bitDecode_bitEncode, no_not_feasible]⟩

/-- Both vertices informed from the start, and one time step. -/
private abbrev twoOriginators : MinimumBroadcastTimeInstance := (2, [(0, 1)], [0, 1], 1)

/-- With both vertices informed, an empty step finishes the broadcast. -/
private theorem twoOriginators_feasible : MinimumBroadcastTimeFeasible twoOriginators := by
  have hb : baseSet twoOriginators = Set.univ := by
    ext v
    fin_cases v <;> simp [baseSet]
  refine ⟨fun _ => Set.univ, fun _ => ∅, hb.symm, rfl, fun j _ _ => ?_⟩
  refine ⟨Set.empty_subset _, fun e he => he.elim, fun e he => he.elim, ?_⟩
  simp

/-- Two originators make the instance malformed for this variant. -/
private theorem twoOriginators_not_wellFormed : ¬ WellFormed twoOriginators := by
  unfold WellFormed MinimumBroadcastTime.WellFormed; decide

/-- The single originator matters: the feasible two-originator instance is rejected. -/
example : MinimumBroadcastTime.WellFormed twoOriginators ∧
    minimumBroadcastTimeSingleOriginatorDec (bitEncode twoOriginators) = false :=
  ⟨by unfold MinimumBroadcastTime.WellFormed; decide, by
    simp [minimumBroadcastTimeSingleOriginatorDec, bitDecode_bitEncode,
      twoOriginators_not_wellFormed]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumBroadcastTimeSingleOriginatorDec [true] = false := by
  have h : bitDecode (α := MinimumBroadcastTimeInstance) [true] = none := rfl
  simp [minimumBroadcastTimeSingleOriginatorDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator
