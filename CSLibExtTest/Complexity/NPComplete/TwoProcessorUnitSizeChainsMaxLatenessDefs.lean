/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessDefs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness

open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs (ChainsWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorUnitSizeChainsMaxLatenessInstance) :
    twoProcessorUnitSizeChainsMaxLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorUnitSizeChainsMaxLatenessFeasible i := by
  simp [twoProcessorUnitSizeChainsMaxLatenessDec, bitDecode_bitEncode]

/-- Arcs that increase the job index form no cycle. -/
private theorem acyclic_of_lt (l : List (ℕ × ℕ)) (h : ∀ a ∈ l, a.1 < a.2) (i : ℕ) :
    ¬ Relation.TransGen (fun i j => (i, j) ∈ l) i i := by
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ l) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hi => lt_irrefl i (key i i hi)

/-- Tasks `(size, due date)`, arcs `arcs`, lateness bound `0`. -/
private abbrev inst (l : List (ℕ × (ℕ × ℕ))) (arcs : List (ℕ × ℕ)) :
    TwoProcessorUnitSizeChainsMaxLatenessInstance :=
  (l, arcs, (0, 0))

/-- With start times `0` and `1`, every slot holds one task. -/
private theorem staggered (l : List (ℕ × (ℕ × ℕ))) (hs : ∀ x ∈ l, x.1 ≤ 2)
    (u : ℕ) : (∑ j ∈ Finset.univ.filter fun j : Fin l.length => (j : ℕ) = u, (l.get j).1) ≤ 2 := by
  by_cases hu : u < l.length
  · rw [show (Finset.univ.filter fun j : Fin l.length => (j : ℕ) = u) = {⟨u, hu⟩} from by
      ext j; simp [Fin.ext_iff]]
    simpa using hs _ (List.get_mem l ⟨u, hu⟩)
  · rw [Finset.filter_false_of_mem fun j _ => by have := j.isLt; omega]
    simp

/-- A size-`2` task due at `1` precedes a size-`1` task due at `2`: both are on time. -/
private theorem chain_on_time : TwoProcessorUnitSizeChainsMaxLatenessFeasible
    (inst [(2, (1, 0)), (1, (2, 0))] [(0, 1)]) :=
  ⟨fun j => j.1, staggered _ (by simp), by decide, by unfold intOf; decide⟩

/-- The arc forces the second task, due at `1`, to complete at `2` or later. -/
private theorem chain_late : ¬ TwoProcessorUnitSizeChainsMaxLatenessFeasible
    (inst [(2, (1, 0)), (1, (1, 0))] [(0, 1)]) := by
  rintro ⟨S, -, harc, hL⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp)
  have e := hL ⟨1, by decide⟩
  change ((S _ + 1 : ℕ) : ℤ) - ((1 : ℕ) - (0 : ℕ) : ℤ) ≤ (0 : ℕ) - (0 : ℕ) at e
  omega

/-- Two unit-size tasks share a slot, but two size-`2` tasks cannot. -/
example : TwoProcessorUnitSizeChainsMaxLatenessFeasible (inst [(1, (1, 0)), (1, (1, 0))] []) ∧
    ¬ TwoProcessorUnitSizeChainsMaxLatenessFeasible (inst [(2, (1, 0)), (2, (1, 0))] []) := by
  refine ⟨⟨fun _ => 0, fun u => ?_, by decide, by unfold intOf; decide⟩, ?_⟩
  · by_cases hu : u = 0
    · subst hu; decide
    · rw [Finset.filter_false_of_mem fun j _ => Ne.symm hu]
      simp
  · rintro ⟨S, hcap, -, hL⟩
    have e0 := hL ⟨0, by decide⟩
    have e1 := hL ⟨1, by decide⟩
    change ((S _ + 1 : ℕ) : ℤ) - ((1 : ℕ) - (0 : ℕ) : ℤ) ≤ (0 : ℕ) - (0 : ℕ) at e0 e1
    have h0 : S ⟨0, by decide⟩ = 0 := by omega
    have h1 : S ⟨1, by decide⟩ = 0 := by omega
    have := hcap 0
    rw [Finset.filter_true_of_mem fun j _ => by fin_cases j <;> assumption] at this
    exact absurd this (by decide)

private theorem chain_wellFormed (l : List (ℕ × (ℕ × ℕ))) (hl : l.length = 2) (hne : l ≠ [])
    (hs : ∀ x ∈ l, x.1 = 1 ∨ x.1 = 2) : WellFormed (inst l [(0, 1)]) :=
  ⟨hne, hs, by simp, by simp [hl], by simp, by simp, acyclic_of_lt _ (by simp)⟩

/-- The decision problem accepts the encoding of the on-time chain. -/
example : twoProcessorUnitSizeChainsMaxLatenessDec
    (bitEncode (inst [(2, (1, 0)), (1, (2, 0))] [(0, 1)])) = true := by
  simp [twoProcessorUnitSizeChainsMaxLatenessDec, bitDecode_bitEncode,
    chain_wellFormed [(2, (1, 0)), (1, (2, 0))] rfl (by simp) (by simp), chain_on_time]

/-- It rejects the encoding of the well-formed late chain. -/
example : WellFormed (inst [(2, (1, 0)), (1, (1, 0))] [(0, 1)]) ∧
    twoProcessorUnitSizeChainsMaxLatenessDec
      (bitEncode (inst [(2, (1, 0)), (1, (1, 0))] [(0, 1)])) = false :=
  ⟨chain_wellFormed _ rfl (by simp) (by simp), by
    simp [twoProcessorUnitSizeChainsMaxLatenessDec, bitDecode_bitEncode, chain_late]⟩

/-- A negative bound: a task due at `3` completing at `1` has lateness `-2`. -/
example : TwoProcessorUnitSizeChainsMaxLatenessFeasible ([(1, (3, 0))], [], (0, 2)) :=
  ⟨fun _ => 0, fun u => (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
    (by decide), by decide, by unfold intOf; decide⟩

/-- Malformed: no tasks, which is vacuously feasible. -/
example : TwoProcessorUnitSizeChainsMaxLatenessFeasible (inst [] []) ∧
    ¬ WellFormed (inst [] []) :=
  ⟨⟨fun _ => 0, fun _ => by simp, by decide, fun j => j.elim0⟩, fun h => h.1 rfl⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorUnitSizeChainsMaxLatenessDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitSizeChainsMaxLatenessInstance) [true] = none := rfl
  simp [twoProcessorUnitSizeChainsMaxLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness
