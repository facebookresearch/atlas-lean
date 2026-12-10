/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths

open SimpleGraph
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumFixedLengthDisjointPathsInstance) :
    maximumFixedLengthDisjointPathsDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumFixedLengthDisjointPathsFeasible i := by
  simp [maximumFixedLengthDisjointPathsDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2`, asking for one path of length two from `0` to `2`. -/
private abbrev yes : MaximumFixedLengthDisjointPathsInstance := (3, [(0, 1), (1, 2)], 0, 2, 1, 2)

/-- The walk `0, 1, 2` in the graph of `yes`. -/
private def path02 : (Graph yes).Walk ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  .cons (v := ⟨1, by decide⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil)

/-- The path instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- The walk `0, 1, 2` is a path of length two, so `yes` is feasible. -/
private theorem yes_feasible : MaximumFixedLengthDisjointPathsFeasible yes :=
  ⟨by decide, by decide, fun _ => path02, fun a b _ => Subsingleton.elim a b,
    fun _ => ⟨by simp [path02, Walk.cons_isPath_iff], by simp [path02]⟩,
    fun a b h => (h (Subsingleton.elim a b)).elim⟩

/-- The path instance is accepted. -/
example : maximumFixedLengthDisjointPathsDec (bitEncode yes) = true := by
  simp [maximumFixedLengthDisjointPathsDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- A single edge `0 - 1`, asking for two paths of length one from `0` to `1`. -/
private abbrev twoCopies : MaximumFixedLengthDisjointPathsInstance := (2, [(0, 1)], 0, 1, 2, 1)

/-- The edge `0 - 1` as a walk in the graph of `twoCopies`. -/
private def edge01 : (Graph twoCopies).Walk ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  .cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil

/-- The edge has no internal vertex, so it is internally disjoint from itself. -/
example : InternallyDisjoint edge01 edge01 := by simp [InternallyDisjoint, edge01]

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

/-- The single-edge instance is well formed. -/
private theorem twoCopies_wellFormed : WellFormed twoCopies := by unfold WellFormed; decide

/-- Injectivity matters: the edge cannot count as two paths, so `twoCopies` is infeasible. -/
private theorem twoCopies_not_feasible : ¬ MaximumFixedLengthDisjointPathsFeasible twoCopies := by
  rintro ⟨hs, ht, P, hinj, hP, -⟩
  have h := hinj (walk_eq_of_length_one (P ⟨0, by decide⟩) (P ⟨1, by decide⟩) (hP _).2 (hP _).2)
  exact absurd (congrArg Fin.val h) (by decide)

/-- The single-edge instance is rejected although it is well formed. -/
example : maximumFixedLengthDisjointPathsDec (bitEncode twoCopies) = false := by
  simp [maximumFixedLengthDisjointPathsDec, bitDecode_bitEncode, twoCopies_not_feasible]

/-- The edge `0 - 1` listed in both directions, asking for one path of length one. -/
private abbrev reversed : MaximumFixedLengthDisjointPathsInstance :=
  (2, [(0, 1), (1, 0)], 0, 1, 1, 1)

/-- The doubly listed edge still gives a path of length one, so `reversed` is feasible. -/
private theorem reversed_feasible : MaximumFixedLengthDisjointPathsFeasible reversed :=
  ⟨by decide, by decide,
    fun _ => .cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil,
    fun a b _ => Subsingleton.elim a b, fun _ => ⟨by simp, by simp⟩,
    fun a b h => (h (Subsingleton.elim a b)).elim⟩

/-- Listing an edge in both directions makes the instance malformed. -/
private theorem reversed_not_wellFormed : ¬ WellFormed reversed := by unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance `reversed` is rejected. -/
example : maximumFixedLengthDisjointPathsDec (bitEncode reversed) = false := by
  simp [maximumFixedLengthDisjointPathsDec, bitDecode_bitEncode, reversed_not_wellFormed]

/-- Malformed: no paths are asked for. -/
example : ¬ WellFormed (2, [(0, 1)], 0, 1, 0, 1) := by unfold WellFormed; decide

/-- Malformed: the terminals coincide. -/
example : ¬ WellFormed (2, [(0, 1)], 0, 0, 1, 1) := by unfold WellFormed; decide

/-- Malformed: the length exceeds the vertex count. -/
example : ¬ WellFormed (2, [(0, 1)], 0, 1, 1, 3) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumFixedLengthDisjointPathsDec [true] = false := by
  have h : bitDecode (α := MaximumFixedLengthDisjointPathsInstance) [true] = none := rfl
  simp [maximumFixedLengthDisjointPathsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
