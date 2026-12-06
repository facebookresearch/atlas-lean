/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgeDeletionKPartitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDeletionKPartition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : EdgeDeletionKPartitionInstance) :
    edgeDeletionKPartitionDec k (bitEncode i) = true ↔
      WellFormed i ∧ EdgeDeletionKPartitionFeasible k i := by
  simp [edgeDeletionKPartitionDec, bitDecode_bitEncode]

/-- The triangle with every edge of weight `w`, and deletion budget `1`. -/
private abbrev tri (w : ℕ) : EdgeDeletionKPartitionInstance :=
  (3, [(0, 1, w), (1, 2, w), (0, 2, w)], 1)

/-- `monochromaticWeight` reads a missing colour as `0`: with no colours every edge counts. -/
example : monochromaticWeight (tri 2) [] = 6 ∧ monochromaticWeight (tri 2) [0, 0, 1] = 2 := by
  decide

/-- Colouring `0, 0, 1` leaves only the edge `0 - 1` monochromatic, of weight `1`. -/
private theorem tri1_feasible : EdgeDeletionKPartitionFeasible 2 (tri 1) :=
  ⟨[0, 0, 1], rfl, by decide, by decide⟩

/-- With two parts the decision problem accepts the unit triangle with budget `1`. -/
example : edgeDeletionKPartitionDec 2 (bitEncode (tri 1)) = true := by
  have hw : WellFormed (tri 1) := by unfold WellFormed edges; decide
  simp [edgeDeletionKPartitionDec, bitDecode_bitEncode, hw, tri1_feasible]

/-- Two colours on a triangle leave a monochromatic edge, of weight `2` here. -/
private theorem tri2_infeasible : ¬ EdgeDeletionKPartitionFeasible 2 (tri 2) := by
  rintro ⟨c, hlen, hcol, hw⟩
  match c, hlen with
  | [a, b, d], _ =>
    have ha := hcol 0 (by decide)
    have hb := hcol 1 (by decide)
    have hd := hcol 2 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb hd
    have key : ∀ x y z : Fin 2,
        2 ≤ monochromaticWeight (tri 2) [(x : ℕ), (y : ℕ), (z : ℕ)] := by decide
    have h2 : 2 ≤ monochromaticWeight (tri 2) [a, b, d] := key ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩
    change _ ≤ 1 at hw
    omega

/-- With two parts the decision problem rejects the well-formed weight-`2` triangle. -/
example : WellFormed (tri 2) ∧ edgeDeletionKPartitionDec 2 (bitEncode (tri 2)) = false := by
  refine ⟨by unfold WellFormed edges; decide, ?_⟩
  simp [edgeDeletionKPartitionDec, bitDecode_bitEncode, tri2_infeasible]

/-- With three parts every vertex gets its own colour and nothing is monochromatic. -/
example : EdgeDeletionKPartitionFeasible 3 (tri 2) := ⟨[0, 1, 2], rfl, by decide, by decide⟩

/-- With one part every edge is monochromatic. -/
example : ¬ EdgeDeletionKPartitionFeasible 1 (tri 1) := by
  rintro ⟨c, hlen, hcol, hw⟩
  match c, hlen with
  | [a, b, d], _ =>
    have ha := hcol 0 (by decide)
    have hb := hcol 1 (by decide)
    have hd := hcol 2 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb hd
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : d = 0 := by omega
    exact absurd hw (by decide)

/-- An edge of weight `0` costs nothing, so it is feasible, but malformed. -/
example : EdgeDeletionKPartitionFeasible 1 ((2, [(0, 1, 0)], 1) : EdgeDeletionKPartitionInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 0)], 1) : EdgeDeletionKPartitionInstance) :=
  ⟨⟨[0, 0], rfl, by decide, by decide⟩, by unfold WellFormed edges; decide⟩

/-- Malformed: the budget `0`, and an edge listed in both directions. -/
example : ¬ WellFormed ((2, [(0, 1, 1)], 0) : EdgeDeletionKPartitionInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 1), (1, 0, 1)], 1) : EdgeDeletionKPartitionInstance) := by
  constructor <;> (unfold WellFormed edges; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : edgeDeletionKPartitionDec k [true] = false := by
  have h : bitDecode (α := EdgeDeletionKPartitionInstance) [true] = none := rfl
  simp [edgeDeletionKPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgeDeletionKPartition
