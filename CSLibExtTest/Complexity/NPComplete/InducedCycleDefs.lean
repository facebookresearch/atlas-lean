/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InducedCycleDefs

namespace MetaMathlibExt.Complexity.NPComplete.InducedCycle

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.InducedPath (InducedPathInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : InducedPathInstance) :
    inducedCycleDec (bitEncode i) = true ↔ InducedPath.WellFormed i ∧ InducedCycleFeasible i := by
  simp [inducedCycleDec, bitDecode_bitEncode]

/-- Any bitstring that decodes to no instance is rejected. -/
private theorem rejects_undecodable (bits : List Bool)
    (h : bitDecode (α := InducedPathInstance) bits = none) :
    inducedCycleDec bits = false := by
  simp [inducedCycleDec, h]

/-- Any malformed instance is rejected. -/
private theorem rejects_malformed (i : InducedPathInstance)
    (h : ¬ InducedPath.WellFormed i) :
    inducedCycleDec (bitEncode i) = false := by
  simp [inducedCycleDec, bitDecode_bitEncode, h]

/-- The triangle on `0, 1, 2`, asking for an induced cycle on three vertices. -/
private abbrev triangle : InducedPathInstance := (3, [(0, 1), (1, 2), (2, 0)], 3)

/-- The path `0 - 1 - 2`, asking for an induced cycle on three vertices. -/
private abbrev path3 : InducedPathInstance := (3, [(0, 1), (1, 2)], 3)

/-- The identity embeds the cycle on three vertices into the triangle, as an induced
subgraph. -/
private theorem triangle_contains (K : ℕ) : (cycleGraph 3).IsIndContained
    (InducedPath.Graph ((3, [(0, 1), (1, 2), (2, 0)], K) : InducedPathInstance)) :=
  ⟨{ toFun := id
     inj' := fun _ _ h => h
     map_rel_iff' := by
       intro a b
       fin_cases a <;> fin_cases b <;>
         simp [cycleGraph_adj, InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph] <;> decide }⟩

/-- The triangle is feasible. -/
private theorem triangle_feasible : InducedCycleFeasible triangle :=
  ⟨3, le_rfl, le_rfl, triangle_contains 3⟩

/-- The path `0 - 1 - 2` has no cycle on three vertices: it would need all three edges among
`0, 1, 2`, and the path has only two. -/
private theorem path3_not_feasible : ¬ InducedCycleFeasible path3 := by
  rintro ⟨m, hm, -, ⟨f⟩⟩
  change 3 ≤ m at hm
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hcard
  obtain rfl : m = 3 := by omega
  have h01 := f.map_rel_iff.2 (show (cycleGraph 3).Adj 0 1 by simp [cycleGraph_adj])
  have h12 := f.map_rel_iff.2 (show (cycleGraph 3).Adj 1 2 by simp [cycleGraph_adj])
  have h02 := f.map_rel_iff.2 (show (cycleGraph 3).Adj 0 2 by simp [cycleGraph_adj]; decide)
  generalize f 0 = a at h01 h02
  generalize f 1 = b at h01 h12
  generalize f 2 = c at h12 h02
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [InducedPath.Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The decision problem accepts the encoding of the triangle. -/
example : inducedCycleDec (bitEncode triangle) = true := by
  have hw : InducedPath.WellFormed triangle := by unfold InducedPath.WellFormed; decide
  simp [inducedCycleDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- It rejects the encoding of the path `0 - 1 - 2`, a well-formed instance with no induced
cycle. -/
example : InducedPath.WellFormed path3 ∧ inducedCycleDec (bitEncode path3) = false :=
  ⟨by unfold InducedPath.WellFormed; decide, by
    simp [inducedCycleDec, bitDecode_bitEncode, path3_not_feasible]⟩

/-- It rejects a malformed feasible instance: with `K = 0` the triangle is still an induced
cycle, and only the requirement `0 < K` rejects it. -/
example : InducedCycleFeasible ((3, [(0, 1), (1, 2), (2, 0)], 0) : InducedPathInstance) ∧
    inducedCycleDec (bitEncode ((3, [(0, 1), (1, 2), (2, 0)], 0) : InducedPathInstance)) =
      false :=
  ⟨⟨3, by decide, le_rfl, triangle_contains 0⟩, rejects_malformed _ (by
    unfold InducedPath.WellFormed; decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : inducedCycleDec [true] = false :=
  rejects_undecodable [true] rfl

/-- A requested cycle length of four exceeds the number of vertices. -/
example :
    inducedCycleDec
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 4) : InducedPathInstance)) =
        false := by
  apply rejects_malformed _
  intro h
  exact (by decide : ¬ (4 : Nat) ≤ 3) h.2.2

end MetaMathlibExt.Complexity.NPComplete.InducedCycle
