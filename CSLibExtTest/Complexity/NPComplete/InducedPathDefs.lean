/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InducedPathDefs

namespace MetaMathlibExt.Complexity.NPComplete.InducedPath

open SimpleGraph
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : InducedPathInstance) :
    inducedPathDec (bitEncode i) = true ↔ WellFormed i ∧ InducedPathFeasible i := by
  simp [inducedPathDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2`, asking for an induced path on three vertices. -/
private abbrev path3 : InducedPathInstance := (3, [(0, 1), (1, 2)], 3)

/-- The triangle on `0, 1, 2`, asking for an induced path on three vertices. -/
private abbrev triangle : InducedPathInstance := (3, [(0, 1), (1, 2), (2, 0)], 3)

/-- The instance `path3` is well formed. -/
example : WellFormed path3 := by unfold WellFormed; decide

/-- The instance `triangle` is well formed. -/
example : WellFormed triangle := by unfold WellFormed; decide

/-- The identity embeds the path on three vertices into the path `0 - 1 - 2`, as an induced
subgraph. -/
private theorem path3_contains (K : ℕ) :
    (pathGraph 3).IsIndContained (Graph ((3, [(0, 1), (1, 2)], K) : InducedPathInstance)) :=
  ⟨{ toFun := id
     inj' := fun _ _ h => h
     map_rel_iff' := by
       intro a b
       fin_cases a <;> fin_cases b <;>
         simp [pathGraph_adj, Graph, Cslib.Complexity.Karp.edgeGraph] }⟩

/-- The instance `path3` is feasible. -/
private theorem path3_feasible : InducedPathFeasible path3 := ⟨3, le_rfl, path3_contains 3⟩

/-- In the triangle any two distinct vertices are adjacent. -/
private theorem triangle_adj (u v : Fin 3) : (Graph triangle).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle has no induced path on three vertices: such a path would use all three
vertices, and its non-adjacent ends would be adjacent in the triangle. -/
private theorem triangle_not_feasible : ¬ InducedPathFeasible triangle := by
  rintro ⟨m, hm, ⟨f⟩⟩
  change 3 ≤ m at hm
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hcard
  obtain rfl : m = 3 := by omega
  have h := (f.map_rel_iff (a := 0) (b := 2)).1
    ((triangle_adj _ _).2 (f.injective.ne (by decide)))
  simp [pathGraph_adj] at h

/-- The decision problem accepts the encoding of `path3`. -/
example : inducedPathDec (bitEncode path3) = true := by
  have hw : WellFormed path3 := by unfold WellFormed; decide
  simp [inducedPathDec, bitDecode_bitEncode, hw, path3_feasible]

/-- It rejects the encoding of `triangle`, a well-formed instance with no induced path on three
vertices. -/
example : inducedPathDec (bitEncode triangle) = false := by
  simp [inducedPathDec, bitDecode_bitEncode, triangle_not_feasible]

/-- It rejects a malformed feasible instance: with `K = 0` the path itself is an induced path of
at least `K` vertices, and only the requirement `0 < K` rejects it. -/
example : InducedPathFeasible ((3, [(0, 1), (1, 2)], 0) : InducedPathInstance) ∧
    inducedPathDec (bitEncode ((3, [(0, 1), (1, 2)], 0) : InducedPathInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2)], 0) : InducedPathInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨3, by decide, path3_contains 0⟩, by simp [inducedPathDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: `K = 4` exceeds the three vertices. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2)], 4) : InducedPathInstance) := by
  unfold WellFormed; decide

/-- Malformed: a loop. -/
example : ¬ WellFormed ((3, [(1, 1)], 1) : InducedPathInstance) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : inducedPathDec [true] = false := by
  have h : bitDecode (α := InducedPathInstance) [true] = none := rfl
  simp [inducedPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.InducedPath
