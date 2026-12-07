/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MinimumBroadcastTimeInstance) :
    minimumBroadcastTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumBroadcastTimeFeasible i := by
  simp [minimumBroadcastTimeDec, bitDecode_bitEncode]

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

/-- The edge `0 - 1`, vertex `0` informed, and one time step. -/
private abbrev yes : MinimumBroadcastTimeInstance := (2, [(0, 1)], [0], 1)

/-- The single-edge instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- The single-edge instance is accepted. -/
example : minimumBroadcastTimeDec (bitEncode yes) = true := by
  simp [minimumBroadcastTimeDec, bitDecode_bitEncode, yes_wellFormed,
    edge_feasible [0] (by simp) (by simp)]

/-- The path `0 - 1 - 2`, vertex `0` informed, and one time step. -/
private abbrev no : MinimumBroadcastTimeInstance := (3, [(0, 1), (1, 2)], [0], 1)

/-- The path instance is well formed. -/
private theorem no_wellFormed : WellFormed no := by unfold WellFormed; decide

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

/-- The path instance is rejected although it is well formed. -/
example : minimumBroadcastTimeDec (bitEncode no) = false := by
  simp [minimumBroadcastTimeDec, bitDecode_bitEncode, no_not_feasible]

/-- The base set `[0, 0]` lists vertex `0` twice. -/
private abbrev repeated : MinimumBroadcastTimeInstance := (2, [(0, 1)], [0, 0], 1)

/-- A repeated base vertex makes the instance malformed. -/
private theorem repeated_not_wellFormed : ¬ WellFormed repeated := by unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance with a repeated base vertex is rejected. -/
example : MinimumBroadcastTimeFeasible repeated ∧
    minimumBroadcastTimeDec (bitEncode repeated) = false :=
  ⟨edge_feasible _ (by simp) (by simp), by
    simp [minimumBroadcastTimeDec, bitDecode_bitEncode, repeated_not_wellFormed]⟩

/-- With every vertex already informed, zero steps suffice. -/
private theorem allInformed_feasible : MinimumBroadcastTimeFeasible (2, [(0, 1)], [0, 1], 0) := by
  refine ⟨fun _ => Set.univ, fun _ => ∅, ?_, rfl, fun j hj (hjK : j ≤ 0) => absurd hj (by omega)⟩
  ext v
  fin_cases v <;> simp [baseSet]

/-- The time bound zero is malformed, although the fully informed instance is feasible. -/
example : MinimumBroadcastTimeFeasible (2, [(0, 1)], [0, 1], 0) ∧
    ¬ WellFormed (2, [(0, 1)], [0, 1], 0) :=
  ⟨allInformed_feasible, by unfold WellFormed; decide⟩

/-- Malformed: a base vertex out of range. -/
example : ¬ WellFormed (2, [(0, 1)], [2], 1) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumBroadcastTimeDec [true] = false := by
  have h : bitDecode (α := MinimumBroadcastTimeInstance) [true] = none := rfl
  simp [minimumBroadcastTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime
