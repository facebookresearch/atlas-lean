/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching
  (MultipleChoiceBranchingInstance MultipleChoiceBranchingFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MultipleChoiceBranchingInstance) :
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec (bitEncode i) = true ↔ WellFormed i ∧ MultipleChoiceBranchingFeasible i := by
  simp [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, bitDecode_bitEncode]

/-- The two-cycle `0 → 1 → 0`, both arcs of weight `1`, in classes `0` and `1`. -/
private abbrev cycle (K : ℕ) : MultipleChoiceBranchingInstance :=
  (2, [(0, 1, 1, 0), (1, 0, 1, 1)], K)

/-- The two-cycle is a well-formed instance for `K = 1` and for `K = 2`. -/
private theorem wellFormed_cycle {K : ℕ} (hK : K = 1 ∨ K = 2) : WellFormed (cycle K) := by
  rcases hK with rfl | rfl <;>
  · refine ⟨by unfold MultipleChoiceBranching.WellFormed; decide, fun u hu v hv => ?_, by decide⟩
    rcases eq_or_ne u v with rfl | h
    · exact .refl
    · refine .single ?_
      interval_cases u <;> interval_cases v <;> simp_all

/-- Keeping the arc `0 → 1` breaks the cycle and meets `K = 1`. -/
example :
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec (bitEncode (cycle 1)) = true := by
  refine (dec_bitEncode _).2 ⟨wellFormed_cycle (Or.inl rfl), [(0, 1, 1, 0)], by simp, by simp,
    by simp, fun v h => ?_, by simp⟩
  have : ∀ {a b}, Relation.TransGen (fun x y => ∃ c ∈ [((0 : ℕ), (1 : ℕ), (1 : ℕ), (0 : ℕ))],
      c.1 = x ∧ c.2.1 = y) a b → a = 0 ∧ b = 1 := by
    intro a b h
    induction h with
    | single h =>
      obtain ⟨c, hc, rfl, rfl⟩ := h
      simp at hc
      simp [hc]
    | tail _ h ih =>
      obtain ⟨c, hc, h1, rfl⟩ := h
      simp at hc
      subst hc
      simp at h1
      omega
  have := this h
  omega

/-- Weight `2` needs both arcs, which close the cycle `0 → 1 → 0`. -/
example :
    WellFormed (cycle 2) ∧
      multipleChoiceBranchingStronglyConnectedEqualWeightsDec (bitEncode (cycle 2)) = false := by
  have hf : ¬ MultipleChoiceBranchingFeasible (cycle 2) := by
    rintro ⟨A', hA', hK, -, hcyc, -⟩
    have hlen : A'.length ≤ 2 := by simpa using hA'.length_le
    have hmap : A'.map (fun a => a.2.2.1) = List.replicate A'.length 1 := by
      refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      have := hA'.subset ha
      simp at this
      rcases this with rfl | rfl <;> rfl
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_one] at hK
    have hK' : 2 ≤ A'.length := hK
    obtain rfl := hA'.eq_of_length (by simp; omega)
    exact hcyc 0 (.tail (.single ⟨(0, 1, 1, 0), by simp, rfl, rfl⟩) ⟨(1, 0, 1, 1), by simp, rfl, rfl⟩)
  exact ⟨wellFormed_cycle (Or.inr rfl), by
    simp [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, bitDecode_bitEncode, hf]⟩

/-- A digraph that is not strongly connected is malformed, although its one arc is a branching
meeting `K = 1`. -/
example :
    MultipleChoiceBranchingFeasible ((2, [(0, 1, 1, 0)], 1) : MultipleChoiceBranchingInstance) ∧
      multipleChoiceBranchingStronglyConnectedEqualWeightsDec
        (bitEncode ((2, [(0, 1, 1, 0)], 1) : MultipleChoiceBranchingInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1, 1, 0)], 1) : MultipleChoiceBranchingInstance) := by
    rintro ⟨-, h, -⟩
    rcases Relation.ReflTransGen.cases_head (h 1 (by decide) 0 (by decide)) with h | ⟨c, ⟨a, ha, h1, -⟩, -⟩
    · exact absurd h (by decide)
    · simp at ha
      simp [ha] at h1
  refine ⟨⟨[(0, 1, 1, 0)], List.Sublist.refl _, by simp, by simp, fun v h => ?_, by simp⟩,
    by simp [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, bitDecode_bitEncode, hw]⟩
  have : ∀ {a b}, Relation.TransGen (fun x y => ∃ c ∈ [((0 : ℕ), (1 : ℕ), (1 : ℕ), (0 : ℕ))],
      c.1 = x ∧ c.2.1 = y) a b → a = 0 ∧ b = 1 := by
    intro a b h
    induction h with
    | single h =>
      obtain ⟨c, hc, rfl, rfl⟩ := h
      simp at hc
      simp [hc]
    | tail _ h ih =>
      obtain ⟨c, hc, h1, rfl⟩ := h
      simp at hc
      subst hc
      simp at h1
      omega
  have := this h
  omega

/-- Arcs of different weights are malformed. -/
example : ¬ WellFormed ((2, [(0, 1, 1, 0), (1, 0, 2, 1)], 1) : MultipleChoiceBranchingInstance) :=
  fun h => absurd (h.2.2 _ (List.mem_cons_self ..) _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..))) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipleChoiceBranchingStronglyConnectedEqualWeightsDec [true] = false := by
  have h : bitDecode (α := MultipleChoiceBranchingInstance) [true] = none := rfl
  simp [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights
