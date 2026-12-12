/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinMaxDisjointConnectingPathsDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths

open SimpleGraph
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MinMaxDisjointConnectingPathsInstance) :
    minMaxDisjointConnectingPathsDec (bitEncode i) = true ↔
      WellFormed i ∧ MinMaxDisjointConnectingPathsFeasible i := by
  simp [minMaxDisjointConnectingPathsDec, bitDecode_bitEncode]

/-- The length of an edge is found in either orientation of its list entry. -/
example : edgeLength (2, [(0, 1, 7)], 0, 1, 1) s(1, 0) = 7 := by decide

/-- An unlisted pair has length `0`. -/
example : edgeLength (3, [(0, 1, 7)], 0, 1, 1) s(0, 2) = 0 := by decide

/-- The triangle `0, 1, 2` with unit lengths, connecting `0` to `1` with paths of length two. -/
private abbrev yes : MinMaxDisjointConnectingPathsInstance :=
  (3, [(0, 1, 1), (0, 2, 1), (2, 1, 1)], 0, 1, 2)

/-- The direct edge from `0` to `1`. -/
private def direct : (Graph yes).Path ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  ⟨.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil, by simp⟩

/-- The detour `0, 2, 1`. -/
private def detour : (Graph yes).Path ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  ⟨.cons (v := ⟨2, by decide⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil),
    by simp [Walk.cons_isPath_iff]⟩

/-- The triangle instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- The two paths: the direct edge first, then the detour. -/
private def twoPaths : Fin 2 → (Graph yes).Path ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  Fin.cases direct fun _ => detour

/-- The direct edge and the detour are distinct, meet only at `0` and `1`, and have lengths one
and two. -/
private theorem yes_feasible : MinMaxDisjointConnectingPathsFeasible yes := by
  refine ⟨by decide, by decide, twoPaths, ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd (congrArg (fun p => p.val.length) h) (by decide)
  · intro a b hab v ha hb
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (revert v; decide)
  · intro j
    fin_cases j <;> decide

/-- The triangle instance is accepted. -/
example : minMaxDisjointConnectingPathsDec (bitEncode yes) = true := by
  simp [minMaxDisjointConnectingPathsDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- Two walks of length one between the same vertices are equal. -/
private theorem walk_eq_of_length_one {V : Type} {G : SimpleGraph V} {u v : V}
    (p q : G.Walk u v) (hp : p.length = 1) (hq : q.length = 1) : p = q := by
  cases p with
  | nil => simp at hp
  | cons h p' =>
    cases q with
    | nil => simp at hq
    | cons h' q' =>
      cases p' with
      | nil =>
        cases q' with
        | nil => rfl
        | cons _ _ => simp at hq
      | cons _ _ => simp at hp

/-- On two vertices every path from `0` to `1` is the edge itself. -/
private theorem length_eq_one {G : SimpleGraph (Fin 2)} {u v : Fin 2} (huv : u ≠ v)
    (p : G.Path u v) : p.val.length = 1 := by
  have h := p.property.length_lt
  simp only [Fintype.card_fin] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp h) with h | h
  · exact absurd (p.val.eq_of_length_eq_zero h) huv
  · exact h

/-- A single edge `0 - 1` of length one, with bound five. -/
private abbrev single : MinMaxDisjointConnectingPathsInstance := (2, [(0, 1, 1)], 0, 1, 5)

/-- The single-edge instance is well formed. -/
private theorem single_wellFormed : WellFormed single := by unfold WellFormed; decide

/-- The two paths must differ, but the single edge is the only path from `0` to `1`. -/
private theorem single_not_feasible : ¬ MinMaxDisjointConnectingPathsFeasible single := by
  rintro ⟨hs, ht, P, hinj, -, -⟩
  have hne : (⟨0, hs⟩ : Fin 2) ≠ ⟨1, ht⟩ := by simp
  have h := hinj (Subtype.ext (walk_eq_of_length_one _ _ (length_eq_one hne (P 0))
    (length_eq_one hne (P 1))))
  exact absurd h (by decide)

/-- The single-edge instance is rejected although it is well formed. -/
example : minMaxDisjointConnectingPathsDec (bitEncode single) = false := by
  simp [minMaxDisjointConnectingPathsDec, bitDecode_bitEncode, single_not_feasible]

/-- The triangle with the bound zero is malformed. -/
example : ¬ WellFormed (3, [(0, 1, 1), (0, 2, 1), (2, 1, 1)], 0, 1, 0) := by
  unfold WellFormed; decide

/-- Malformed: an edge listed in both directions, with different lengths. -/
example : ¬ WellFormed (2, [(0, 1, 1), (1, 0, 2)], 0, 1, 5) := by unfold WellFormed; decide

/-- Malformed: the terminals coincide. -/
example : ¬ WellFormed (2, [(0, 1, 1)], 0, 0, 5) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minMaxDisjointConnectingPathsDec [true] = false := by
  have h : bitDecode (α := MinMaxDisjointConnectingPathsInstance) [true] = none := rfl
  simp [minMaxDisjointConnectingPathsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinMaxDisjointConnectingPaths
