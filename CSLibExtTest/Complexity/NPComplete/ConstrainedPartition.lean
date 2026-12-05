/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConstrainedPartition

/-!
# Tests for the NP-completeness of CONSTRAINED PARTITION

The decision language on concrete encoded instances (a yes-instance, a no-instance ruled out only
by the count `K`, repeated positions in `S`, a malformed index, an undecodable bit string), the
exact statement of the NP-completeness theorem and its two halves, and the side-condition
decider on packed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode bitDecode_bitEncode)

private theorem accepts (i : ConstrainedPartitionInstance) :
    constrainedPartitionDec (bitEncode i) = true ↔
      WellFormed i ∧ ConstrainedPartitionFeasible i := by
  simp [constrainedPartitionDec, bitDecode_bitEncode]

/-- A witness can be checked by enumerating subsets of the finite set of positions. -/
private theorem feasible_finite (i : ConstrainedPartitionInstance) :
    ConstrainedPartitionFeasible i ↔
      ∃ A ∈ (Finset.range i.1.length).powerset,
        ∑ j ∈ A, i.1.getD j 0 = ∑ j ∈ Finset.range i.1.length \ A, i.1.getD j 0 ∧
          i.2.2.2 ≤ (i.2.2.1.toFinset.filter fun j => (j ∈ A ↔ i.2.1 ∈ A)).card := by
  simp only [ConstrainedPartitionFeasible, Finset.mem_powerset]

/-- The two weights can be split evenly; selecting position zero puts one member of `S`
on the distinguished side. -/
example : constrainedPartitionDec (bitEncode (([2, 2], 0, [0, 1], 1) :
    ConstrainedPartitionInstance)) = true := by
  apply (accepts _).2
  refine ⟨by unfold WellFormed; decide, {0}, by decide, by decide, by decide⟩

/-- Raising the required count to two rules out both balanced splits. -/
example : constrainedPartitionDec (bitEncode (([2, 2], 0, [0, 1], 2) :
    ConstrainedPartitionInstance)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hf := (feasible_finite _).1 ((accepts _).1 h).2
  revert hf
  decide

/-- A repeated position is counted once, not twice. -/
example : constrainedPartitionDec (bitEncode (([2, 2], 0, [0, 0], 2) :
    ConstrainedPartitionInstance)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hf := (feasible_finite _).1 ((accepts _).1 h).2
  revert hf
  decide

/-- An index equal to the list length is malformed. -/
example : constrainedPartitionDec (bitEncode (([2, 2], 2, [0], 1) :
    ConstrainedPartitionInstance)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact absurd ((accepts _).1 h).1 (by unfold WellFormed; decide)

/-- A lone continuation bit does not decode. -/
example : constrainedPartitionDec [true] = false := by
  have bad : bitDecode (α := ConstrainedPartitionInstance) [true] = none := rfl
  simp [constrainedPartitionDec, bad]

/-! ### The theorem and its halves -/

/-- The proved statement is the NP-completeness statement, membership and hardness. -/
example :
    constrainedPartitionDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L constrainedPartitionDec :=
  constrainedPartition_npComplete

example : constrainedPartitionDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  Membership.constrainedPartitionDec_mem_NP

example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.CookLevin.PolyManyOneRed L constrainedPartitionDec :=
  constrainedPartition_npHard L hL

/-! ### The side-condition decider -/

/-- Four positions, witness `1010`, `a₀ = 2` selected, two selected positions in `S = [0, 1, 2]`,
so `K = 2` is met. -/
example : SideDecider.decideSide (SideDecider.pack 4 [true, false, true, false] 2 2 [0, 1, 2]) =
    true := by
  rw [SideDecider.decideSide_pack]
  decide

/-- With the same data, `K = 3` exceeds the two selected positions in `S`. -/
example : SideDecider.decideSide (SideDecider.pack 4 [true, false, true, false] 2 3 [0, 1, 2]) =
    false := by
  rw [SideDecider.decideSide_pack]
  decide

/-- `a₀ = 1` is not selected. -/
example : SideDecider.decideSide (SideDecider.pack 4 [true, false, true, false] 1 1 [0]) =
    false := by
  rw [SideDecider.decideSide_pack]
  decide

/-- A witness shorter than the number of positions is rejected. -/
example : SideDecider.decideSide (SideDecider.pack 4 [true, false, true] 0 1 [0]) = false := by
  rw [SideDecider.decideSide_pack]
  decide

/-- A repeated position in `S` is counted once. -/
example : SideDecider.selectedInS [0, 0] [true, false] = 1 := by decide

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition
