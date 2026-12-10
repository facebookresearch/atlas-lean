/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitTaskSizeInTreeCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitTaskSizeInTreeCompletion

open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorUnitTaskSizeInstance) :
    twoProcessorUnitTaskSizeInTreeCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorUnitTaskSizeCompletionFeasible i := by
  simp [twoProcessorUnitTaskSizeInTreeCompletionDec, bitDecode_bitEncode]

/-- A precedence path starts with an arc out of its first job and ends with an arc into its last
job. -/
private theorem path_ends {n : ℕ} (A : List (ℕ × ℕ)) {a b : Fin n}
    (h : Relation.TransGen (Prec A) a b) :
    (∃ x, ((a : ℕ), x) ∈ A) ∧ ∃ y, (y, (b : ℕ)) ∈ A := by
  induction h with
  | single h => exact ⟨⟨_, h⟩, ⟨_, h⟩⟩
  | tail _ h ih => exact ⟨ih.1, ⟨_, h⟩⟩

/-- On the one arc `0 → 1`, a path runs from `0` to `1`. -/
private theorem path_arc {n : ℕ} {a b : Fin n} (h : Relation.TransGen (Prec [(0, 1)]) a b) :
    (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := path_ends _ h
  simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
  exact ⟨hx.1, hy.2⟩

/-- Task sizes `2` and `1`, the arc `0 → 1`, total-completion bound `K`. -/
private abbrev chain (K : ℕ) : TwoProcessorUnitTaskSizeInstance := ([2, 1], [(0, 1)], K)

private theorem chain_base (K : ℕ) : SizesPrecWellFormed (chain K) :=
  ⟨by simp, by simp, fun j h => by have := path_arc h; omega⟩

/-- Task `0` uses both processors at `0` and task `1` runs at `1`: total `3`. -/
private theorem chain_three : TwoProcessorUnitTaskSizeCompletionFeasible (chain 3) := by
  refine ⟨fun j => j.1, ⟨fun t => ?_, fun a b h => ?_⟩, by decide⟩
  · rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | ht
    · decide
    · decide
    · rw [Finset.filter_false_of_mem fun j _ => by
        dsimp only; have := j.isLt; change _ < 2 at this; omega]
      simp
  · have := path_arc (.single h)
    change (a : ℕ) + 1 ≤ b
    omega

/-- Task `1` waits for task `0`, so the completions are at least `1` and `2`. -/
private theorem chain_two : ¬ TwoProcessorUnitTaskSizeCompletionFeasible (chain 2) := by
  rintro ⟨σ, ⟨-, hp⟩, hK⟩
  have := hp ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec])
  change ∑ j : Fin 2, (σ j + 1) ≤ 2 at hK
  rw [Fin.sum_univ_two] at hK
  change σ ⟨0, by decide⟩ + 1 + (σ ⟨1, by decide⟩ + 1) ≤ 2 at hK
  omega

/-- Two tasks of size `2` cannot share a time slot. -/
example (σ : Fin ([2, 2] : List ℕ).length → ℕ) (h : σ ⟨0, by decide⟩ = σ ⟨1, by decide⟩) :
    ¬ IsSchedule [2, 2] [] σ := by
  rintro ⟨hcap, -⟩
  have := hcap (σ ⟨0, by decide⟩)
  rw [Finset.filter_true_of_mem fun j _ => by fin_cases j <;> first | rfl | exact h.symm] at this
  exact absurd this (by decide)

/-- Malformed: a task of size `0`, which takes no processor, so the instance is feasible. -/
example : TwoProcessorUnitTaskSizeCompletionFeasible ([0], [], 1) ∧
    ¬ SizesPrecWellFormed (([0], [], 1) : TwoProcessorUnitTaskSizeInstance) := by
  refine ⟨⟨fun _ => 0, ⟨fun t => ?_, fun a b h => by simp [Prec] at h⟩, by decide⟩,
    fun h => absurd (h.1 0 (by simp)).1 (by decide)⟩
  refine (Finset.sum_eq_zero fun j _ => ?_).trans_le (Nat.zero_le _)
  fin_cases j
  rfl

private theorem chain_wellFormed (K : ℕ) : WellFormed (chain K) := by
  refine ⟨chain_base K, fun j a b ha hb => Fin.ext ?_⟩
  have := (path_arc ha.1).2
  have := (path_arc hb.1).2
  omega

/-- The decision problem accepts the encoding of `chain 3`. -/
example : twoProcessorUnitTaskSizeInTreeCompletionDec (bitEncode (chain 3)) = true := by
  simp [twoProcessorUnitTaskSizeInTreeCompletionDec, bitDecode_bitEncode, chain_wellFormed,
    chain_three]

/-- It rejects the encoding of the well-formed instance `chain 2`. -/
example : WellFormed (chain 2) ∧
    twoProcessorUnitTaskSizeInTreeCompletionDec (bitEncode (chain 2)) = false :=
  ⟨chain_wellFormed 2, by
    simp [twoProcessorUnitTaskSizeInTreeCompletionDec, bitDecode_bitEncode, chain_two]⟩

/-- Malformed: task `0` has the two immediate successors `1` and `2`, which is no in-tree. -/
example : ¬ WellFormed (([1, 1, 1], [(0, 1), (0, 2)], 9) : TwoProcessorUnitTaskSizeInstance) := by
  rintro ⟨-, h⟩
  have imm : ∀ b : Fin 3, (b : ℕ) ≠ 0 → ((0 : ℕ), (b : ℕ)) ∈ [(0, 1), (0, 2)] →
      Relation.TransGen (Prec [(0, 1), (0, 2)]) ⟨0, by decide⟩ b ∧
        ∀ c, ¬ (Relation.TransGen (Prec [(0, 1), (0, 2)]) ⟨0, by decide⟩ c ∧
          Relation.TransGen (Prec [(0, 1), (0, 2)]) c b) := by
    intro b hb hm
    refine ⟨.single hm, fun c ⟨h1, h2⟩ => ?_⟩
    obtain ⟨-, ⟨y, hy⟩⟩ := path_ends _ h1
    obtain ⟨⟨x, hx⟩, -⟩ := path_ends _ h2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx hy
    omega
  have := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (imm _ (by decide) (by simp))
    (imm _ (by decide) (by simp))
  exact absurd this (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorUnitTaskSizeInTreeCompletionDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitTaskSizeInstance) [true] = none := rfl
  simp [twoProcessorUnitTaskSizeInTreeCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitTaskSizeInTreeCompletion
