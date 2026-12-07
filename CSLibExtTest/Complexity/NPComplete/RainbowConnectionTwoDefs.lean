/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RainbowConnectionTwoDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.RainbowConnectionTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RainbowConnectionTwoInstance) :
    rainbowConnectionTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ RainbowConnectionTwoFeasible i := by
  simp [rainbowConnectionTwoDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`. -/
private abbrev edge : RainbowConnectionTwoInstance := (2, [(0, 1)])

/-- The path `0 - 1 - 2 - 3`. -/
private abbrev path4 : RainbowConnectionTwoInstance := (4, [(0, 1), (1, 2), (2, 3)])

private theorem edge_adj : (Graph edge).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

private theorem edge_wellFormed : WellFormed edge := by
  refine ⟨by decide, ?_⟩
  have r : ∀ v : Fin 2, (Graph edge).Reachable 0 v := fun v => by
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact edge_adj.reachable
  exact SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨0, r⟩

/-- One color suffices on a single edge: every pair is joined by a path of at most one edge. -/
private theorem edge_feasible : RainbowConnectionTwoFeasible edge := by
  refine ⟨fun _ => 0, fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · exact ⟨.nil, by simp, by simp⟩
  · exact ⟨.cons edge_adj .nil, by simp [edge_adj.ne], by simp⟩
  · exact ⟨.cons edge_adj.symm .nil, by simp [edge_adj.symm.ne], by simp⟩
  · exact ⟨.nil, by simp, by simp⟩

/-- In the path, an edge raises the vertex index by at most one. -/
private theorem path4_adj_le {u w : Fin 4} (h : (Graph path4).Adj u w) : (w : ℕ) ≤ u + 1 := by
  fin_cases u <;> fin_cases w <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A walk in the path from `u` to `v` has at least `v - u` edges. -/
private theorem path4_walk_le {u v : Fin 4} (p : (Graph path4).Walk u v) :
    (v : ℕ) ≤ u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := path4_adj_le h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem path4_wellFormed : WellFormed path4 := by
  refine ⟨by decide, ?_⟩
  have a : ∀ k : Fin 3, (Graph path4).Adj k.castSucc k.succ := fun k => by
    fin_cases k <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have r : ∀ v : Fin 4, (Graph path4).Reachable 0 v := fun v => by
    have r1 := (a 0).reachable
    have r2 := r1.trans (a 1).reachable
    have r3 := r2.trans (a 2).reachable
    fin_cases v
    exacts [SimpleGraph.Reachable.refl _, r1, r2, r3]
  exact SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨0, r⟩

/-- The only route from `0` to `3` has three edges, which two colors cannot make rainbow. -/
private theorem path4_infeasible : ¬ RainbowConnectionTwoFeasible path4 := by
  rintro ⟨c, hc⟩
  obtain ⟨p, -, hnd⟩ := hc 0 3
  have hl := path4_walk_le p
  have := hnd.length_le_card
  simp only [List.length_map, SimpleGraph.Walk.length_darts, Fintype.card_fin] at this
  change 3 ≤ 0 + p.length at hl
  omega

/-- The decision problem accepts `edge`. -/
example : rainbowConnectionTwoDec (bitEncode edge) = true :=
  (dec_bitEncode _).2 ⟨edge_wellFormed, edge_feasible⟩

/-- It rejects the well-formed path on four vertices. -/
example : WellFormed path4 ∧ rainbowConnectionTwoDec (bitEncode path4) = false :=
  ⟨path4_wellFormed, by
    simp [rainbowConnectionTwoDec, bitDecode_bitEncode, path4_infeasible]⟩

/-- Malformed: the edge listed in both orientations, though one color still works. -/
example : RainbowConnectionTwoFeasible (2, [(0, 1), (1, 0)]) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)]) : RainbowConnectionTwoInstance) := by
  have hadj : (Graph ((2, [(0, 1), (1, 0)]) : RainbowConnectionTwoInstance)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨⟨fun _ => 0, fun u v => ?_⟩, fun h => absurd (h.1.2 (0, 1) (by simp)).2.2.2 (by simp)⟩
  fin_cases u <;> fin_cases v
  · exact ⟨.nil, by simp, by simp⟩
  · exact ⟨.cons hadj .nil, by simp [hadj.ne], by simp⟩
  · exact ⟨.cons hadj.symm .nil, by simp [hadj.symm.ne], by simp⟩
  · exact ⟨.nil, by simp, by simp⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : rainbowConnectionTwoDec [true] = false := by
  have h : bitDecode (α := RainbowConnectionTwoInstance) [true] = none := rfl
  simp [rainbowConnectionTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.RainbowConnectionTwo
