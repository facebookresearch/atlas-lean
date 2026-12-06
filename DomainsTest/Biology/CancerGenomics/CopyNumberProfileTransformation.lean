/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CopyNumberProfileTransformation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Copy-number profile transformation examples

* **Zero absorption.** Deleting the single copy of a position and then amplifying it leaves the
  position null, and no sequence turns `(0)` into `(1)`: that distance is `⊤`.
* **Staircase bound attained.** `w = (2, 3, 4) - (1, 1, 1) = (1, 2, 3)` is a staircase of length
  `3`, and three unit deletions realize it, so `d_any = 3`. With a null target the bound fails:
  `(1, 2) → (0, 0)` takes one event although `(1, 2)` is a staircase of length `2`.
* **Amp-first reordering.** `(2)` with a deletion by `1` then an amplification by `3` reaches
  `(4)`, and so does the amp-first order. With a null target the reordering can change the result;
  equivalently, moving a deletion first can break a valid amp-first sequence.
* **Cost functions.** `mdc` forbids a deletion by `3` that `dbl` and `any` allow at cost `1`;
  `dbl` and `mdc` forbid an amplification from `1` to `3` that `any` allows; `onlyDeletions`
  forbids every amplification. An event's cost includes its null positions.
* **Monotonicity can be strict.** Deleting the middle position of `(2, 3, 2) → (1, 1, 1)` lowers
  the `any` distance from at least `2` to at most `1`.
* **The bounded decision problem** accepts the encoding of `((2, 3, 4), (1, 1, 1), 3)`, rejects it
  with `k = 2`, and rejects an instance with a null position whatever its distance.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CopyNumberProfileTransformation

open Domains.Biology.CancerGenomics.CopyNumberProfileTransformation
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

/-! ### Zero absorption -/

/-- Deleting the only copy, then amplifying by `5`, leaves the position null. -/
theorem loss_then_amplification :
    applySeq ![1] [⟨0, 0, -1, le_rfl, by decide⟩, ⟨0, 0, 5, le_rfl, by decide⟩] = ![0] := by
  decide

/-- A deletion larger than the copy number truncates at `0`. -/
theorem deletion_truncates : (⟨0, 0, -5, le_rfl, by decide⟩ : Event 1).apply ![2] = ![0] := by
  decide

/-- An amplification leaves a null position null, while it amplifies a non-null one. -/
theorem amplification_skips_null :
    (⟨0, 1, 3, by decide, by decide⟩ : Event 2).apply ![0, 2] = ![0, 5] := by
  decide

/-- No sequence of events turns a lost position back into a present one. -/
theorem distance_lost_position : distance any ![0] ![1] = ⊤ := by
  unfold distance
  refine iInf₂_eq_top.2 fun E hE => ?_
  have h := congrFun hE 0
  rw [applySeq_eq_zero (u := ![0]) (i := 0) rfl E] at h
  exact absurd h (by decide)

/-! ### The staircase bound -/

private theorem noNull_one : NoNullPosition (![1, 1, 1] : Profile 3) := by
  intro i
  fin_cases i <;> decide

private theorem staircase_123 : IsStaircase (difference ![2, 3, 4] ![1, 1, 1]) 0 2 := by
  refine ⟨by decide, by decide, ?_⟩
  intro x _ y _ hxy
  revert x y
  decide

/-- The staircase `(1, 2, 3)` forces three events, and three unit deletions suffice. -/
theorem distance_staircase_witness : distance any ![2, 3, 4] ![1, 1, 1] = 3 := by
  refine le_antisymm ?_ ?_
  · unfold distance
    refine iInf₂_le_of_le [⟨0, 2, -1, by decide, by decide⟩, ⟨1, 2, -1, by decide, by decide⟩,
      ⟨2, 2, -1, le_rfl, by decide⟩] (by decide) ?_
    rw [seqCost_any]
    rfl
  · have h := le_distance_of_isStaircase isUnitCost_any noNull_one staircase_123
    exact h

/-- Without the hypothesis that the target has no null position, the staircase bound fails:
`(1, 2) - (0, 0) = (1, 2)` is a staircase of length `2`, yet one deletion turns `(1, 2)` into
`(0, 0)`. -/
theorem staircase_needs_no_null :
    IsStaircase (difference ![1, 2] ![0, 0]) 0 1 ∧ distance any ![1, 2] ![0, 0] ≤ 1 := by
  refine ⟨⟨by decide, by decide, fun x _ y _ hxy => ?_⟩, ?_⟩
  · revert x y
    decide
  · unfold distance
    refine iInf₂_le_of_le [⟨0, 1, -2, by decide, by decide⟩] (by decide) ?_
    rw [seqCost_any]
    rfl

/-! ### Amp-first reordering -/

/-- The deletion of one copy at the single position. -/
abbrev del1 : Event 1 := ⟨0, 0, -1, le_rfl, by decide⟩
/-- The amplification by one copy at the single position. -/
abbrev amp1 : Event 1 := ⟨0, 0, 1, le_rfl, by decide⟩
/-- The amplification by three copies at the single position. -/
abbrev amp3 : Event 1 := ⟨0, 0, 3, le_rfl, by decide⟩

/-- A deletion then an amplification turns `(2)` into `(4)`; by Proposition 2 the amp-first
order does too. -/
theorem ampFirst_example : applySeq ![2] [del1, amp3] = ![4] ∧ applySeq ![2] [amp3, del1] = ![4] :=
  ⟨by decide, applySeq_eq_of_isAmpFirstReordering (E := [del1, amp3])
    (fun i => by fin_cases i; decide) (by decide)
    ⟨List.Perm.swap _ _ _, [amp3], [del1], rfl, by simp, by simp⟩⟩

/-- Order matters once a position can be lost. Read one way, with the null target `(0)`, the
amp-first reordering changes the result: `(1)` loses its copy under a deletion then an
amplification, but keeps it in the amp-first order. Read the other way, with the non-null target
`(1)`, moving the deletion first breaks the valid amp-first sequence. -/
theorem ampFirst_needs_no_null :
    applySeq ![1] [del1, amp1] = ![0] ∧ applySeq ![1] [amp1, del1] = ![1] := by
  decide

/-! ### Cost functions -/

/-- A deletion by `3` from `4`: forbidden by `mdc`, cost `1` under `dbl` and `any`. -/
theorem cost_deletion_by_three :
    eventCost mdc ![4] ⟨0, 0, -3, le_rfl, by decide⟩ = ⊤ ∧
      eventCost dbl ![4] ⟨0, 0, -3, le_rfl, by decide⟩ = 1 ∧
      eventCost any ![4] ⟨0, 0, -3, le_rfl, by decide⟩ = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [eventCost, mdc, dbl, any]

/-- An amplification from `1` to `3`: forbidden by `mdc` and `dbl`, cost `1` under `any`; from `1`
to `2` it costs `1` under both `mdc` and `dbl`. -/
theorem cost_amplification :
    eventCost mdc ![1] ⟨0, 0, 2, le_rfl, by decide⟩ = ⊤ ∧
      eventCost dbl ![1] ⟨0, 0, 2, le_rfl, by decide⟩ = ⊤ ∧
      eventCost any ![1] ⟨0, 0, 2, le_rfl, by decide⟩ = 1 ∧
      eventCost mdc ![1] ⟨0, 0, 1, le_rfl, by decide⟩ = 1 ∧
      eventCost dbl ![1] ⟨0, 0, 1, le_rfl, by decide⟩ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [eventCost, mdc, dbl, any]

/-- `onlyDeletions` forbids every amplification. -/
theorem cost_onlyDeletions_amplification :
    eventCost onlyDeletions ![1] ⟨0, 0, 1, le_rfl, by decide⟩ = ⊤ := by
  simp [eventCost, onlyDeletions]

/-- The cost of an event is a maximum over all affected positions, null ones included: amplifying
`(0, 3)` by `1` is forbidden by `dbl` because of the null position. -/
theorem cost_includes_null_position :
    eventCost dbl ![0, 3] ⟨0, 1, 1, by decide, by decide⟩ = ⊤ := by
  refine top_le_iff.1 (le_trans ?_ (Finset.le_sup (f := fun i => dbl ((![0, 3] : Profile 2) i, 1))
    (by decide : (0 : Fin 2) ∈ Finset.Icc 0 1)))
  simp [dbl]

/-- Of the four named cost functions, all are unit-cost, and all but `mdc` are
deletion-permissive. -/
theorem named_cost_functions :
    (IsUnitCost mdc ∧ IsUnitCost dbl ∧ IsUnitCost any ∧ IsUnitCost onlyDeletions) ∧
      (¬ IsDeletionPermissive mdc ∧ IsDeletionPermissive dbl ∧ IsDeletionPermissive any ∧
        IsDeletionPermissive onlyDeletions) :=
  ⟨⟨isUnitCost_mdc, isUnitCost_dbl, isUnitCost_any, isUnitCost_onlyDeletions⟩,
    ⟨not_isDeletionPermissive_mdc, isDeletionPermissive_dbl, isDeletionPermissive_any,
      isDeletionPermissive_onlyDeletions⟩⟩

/-! ### Monotonicity -/

/-- Deleting the middle position of `(2, 3, 2) → (1, 1, 1)`: the distance drops from at least `2`
(the staircase `(1, 2)`) to at most `1`, consistently with Proposition 1. -/
theorem removeNth_strict :
    Fin.removeNth 1 (![2, 3, 2] : Profile 3) = ![2, 2] ∧
      Fin.removeNth 1 (![1, 1, 1] : Profile 3) = ![1, 1] ∧
      distance any ![2, 2] ![1, 1] ≤ 1 ∧ 2 ≤ distance any ![2, 3, 2] ![1, 1, 1] ∧
      distance any (Fin.removeNth 1 (![2, 3, 2] : Profile 3)) (Fin.removeNth 1 ![1, 1, 1]) ≤
        distance any ![2, 3, 2] ![1, 1, 1] := by
  refine ⟨by decide, by decide, ?_, ?_, distance_removeNth_le any _ _ 1⟩
  · unfold distance
    refine iInf₂_le_of_le [⟨0, 1, -1, by decide, by decide⟩] (by decide) ?_
    rw [seqCost_any]
    rfl
  · have hs : IsStaircase (difference ![2, 3, 2] ![1, 1, 1]) 0 1 :=
      ⟨by decide, by decide, fun x hx y hy hxy => by
        revert hx hy hxy
        revert x y
        decide⟩
    exact le_distance_of_isStaircase isUnitCost_any noNull_one hs

/-! ### The bounded decision problem -/

private theorem profile_234 : (fun i : Fin 3 => [2, 3, 4].getD i 0) = ![2, 3, 4] := by
  funext i
  fin_cases i <;> rfl

private theorem profile_111 : (fun i : Fin 3 => [1, 1, 1].getD i 0) = ![1, 1, 1] := by
  funext i
  fin_cases i <;> rfl

private theorem bounded_234 : IsBoundedInstance (Polynomial.C 4) ([2, 3, 4], [1, 1, 1], 3) := by
  refine ⟨rfl, ?_⟩
  simp only [Polynomial.eval_C]
  decide

/-- The bounded problem accepts `((2, 3, 4), (1, 1, 1), 3)` for `any`, since
`d_any = 3 ≤ 3`. -/
theorem dec_accepts :
    boundedTransformationDec any (Polynomial.C 4)
      (bitEncode (([2, 3, 4], [1, 1, 1], 3) : List ℕ × List ℕ × ℕ)) = true := by
  unfold boundedTransformationDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  refine ⟨bounded_234, ?_⟩
  change distance any (fun i : Fin 3 => [2, 3, 4].getD i 0) (fun i => [1, 1, 1].getD i 0) ≤
    ((3 : ℕ) : ℕ∞)
  rw [profile_234, profile_111, distance_staircase_witness]
  rfl

/-- The bounded problem rejects `((2, 3, 4), (1, 1, 1), 2)`, since `d_any = 3 > 2`. -/
theorem dec_rejects_small_bound :
    boundedTransformationDec any (Polynomial.C 4)
      (bitEncode (([2, 3, 4], [1, 1, 1], 2) : List ℕ × List ℕ × ℕ)) = false := by
  unfold boundedTransformationDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_false_iff_not]
  intro h
  have h2 : distance any (fun i : Fin 3 => [2, 3, 4].getD i 0) (fun i => [1, 1, 1].getD i 0) ≤
      ((2 : ℕ) : ℕ∞) := h.2
  rw [profile_234, profile_111, distance_staircase_witness] at h2
  exact absurd h2 (by decide)

/-- The bounded problem rejects an instance with a null position, here `((1), (0), 5)`, although
one deletion turns `(1)` into `(0)`. -/
theorem dec_rejects_null_position :
    boundedTransformationDec any (Polynomial.C 4)
      (bitEncode (([1], [0], 5) : List ℕ × List ℕ × ℕ)) = false := by
  unfold boundedTransformationDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_false_iff_not]
  intro h
  have := (h.1.2 0 (by simp)).1
  exact absurd this (by decide)

end DomainsTest.Biology.CancerGenomics.CopyNumberProfileTransformation
