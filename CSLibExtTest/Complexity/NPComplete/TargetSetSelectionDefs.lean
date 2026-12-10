/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TargetSetSelectionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TargetSetSelection

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2` with threshold `1` everywhere and bound `1`. -/
private abbrev path : TargetSetSelectionInstance := (3, [(0, 1), (1, 2)], [1, 1, 1], 1)

/-- Two vertices without an edge, threshold `1` each, bound `1`. -/
private abbrev apart : TargetSetSelectionInstance := (2, [], [1, 1], 1)

example (i : TargetSetSelectionInstance) :
    targetSetSelectionDec (bitEncode i) = true ↔ WellFormed i ∧ TargetSetSelectionFeasible i := by
  simp [targetSetSelectionDec, bitDecode_bitEncode]

/-- A vertex active after `k` rounds stays active. -/
private theorem activated_mono (i : TargetSetSelectionInstance) (S : Set (Fin i.1)) (k : ℕ) :
    activated i S k ⊆ activated i S (k + 1) :=
  Set.subset_union_left

private theorem path_neighbors (v : Fin 3) :
    (Graph path).neighborSet v = {w : Fin 3 | (v : ℕ) + 1 = w ∨ (w : ℕ) + 1 = v} := by
  ext w
  fin_cases v <;> fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Activation spreads one edge per round: from `{0}`, vertex `1` is active after one round and
vertex `2` only after two. -/
private theorem path_rounds :
    (⟨1, by decide⟩ : Fin 3) ∈ activated path {⟨0, by decide⟩} 1 ∧
      (⟨2, by decide⟩ : Fin 3) ∉ activated path {⟨0, by decide⟩} 1 ∧
      (⟨2, by decide⟩ : Fin 3) ∈ activated path {⟨0, by decide⟩} 2 := by
  have n1 : (Graph path).neighborSet ⟨1, by decide⟩ ∩ {⟨0, by decide⟩} = {⟨0, by decide⟩} := by
    ext w; rw [path_neighbors]; fin_cases w <;> simp
  have n2 : (Graph path).neighborSet ⟨2, by decide⟩ ∩ {⟨0, by decide⟩} = ∅ := by
    ext w; rw [path_neighbors]; fin_cases w <;> simp
  have h1 : (⟨1, by decide⟩ : Fin 3) ∈ activated path {⟨0, by decide⟩} 1 := by
    refine Or.inr ?_
    show threshold path ⟨1, by decide⟩ ≤ _
    simp only [activated]
    rw [n1, Set.ncard_singleton]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · rintro (h | h)
    · simp [activated] at h
    · change threshold path ⟨2, by decide⟩ ≤ _ at h
      simp only [activated] at h
      rw [n2, Set.ncard_empty] at h
      exact absurd h (by decide)
  · refine Or.inr ?_
    show threshold path ⟨2, by decide⟩ ≤ _
    have : (Graph path).neighborSet ⟨2, by decide⟩ ∩ activated path {⟨0, by decide⟩} 1 =
        {⟨1, by decide⟩} := by
      ext w
      constructor
      · rintro ⟨hw, -⟩
        rw [path_neighbors] at hw
        fin_cases w <;> simp_all
      · rintro rfl
        exact ⟨by rw [path_neighbors]; simp, h1⟩
    rw [this, Set.ncard_singleton]
    rfl

private theorem path_feasible : TargetSetSelectionFeasible path := by
  refine ⟨{⟨0, by decide⟩}, (Finset.card_singleton _).le, ?_⟩
  rw [Finset.coe_singleton]
  refine Set.eq_univ_of_forall fun v => ?_
  show v ∈ activated path {⟨0, by decide⟩} (2 + 1)
  obtain ⟨-, -, h2⟩ := path_rounds
  have m01 := activated_mono path {⟨0, by decide⟩} 0
  have m12 := activated_mono path {⟨0, by decide⟩} 1
  have m23 := activated_mono path {⟨0, by decide⟩} 2
  fin_cases v
  · exact m23 (m12 (m01 (Set.mem_singleton _)))
  · exact m23 (m12 path_rounds.1)
  · exact m23 h2

/-- Without edges no vertex ever gets an active neighbor, so the active set never grows. -/
private theorem apart_activated (S : Set (Fin 2)) (k : ℕ) : activated apart S k = S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [activated, ih]
    refine Set.union_eq_left.mpr fun v hv => ?_
    have : (Graph apart).neighborSet v = ∅ := by
      ext w; simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    change threshold apart v ≤ _ at hv
    rw [this, Set.empty_inter, Set.ncard_empty] at hv
    have : threshold apart v = 1 := by fin_cases v <;> rfl
    omega

private theorem apart_infeasible : ¬ TargetSetSelectionFeasible apart := by
  rintro ⟨S, hS, h⟩
  rw [apart_activated] at h
  have : S = Finset.univ := by
    ext v; simp only [Finset.mem_univ, iff_true]
    exact (Set.ext_iff.mp h v).mpr trivial
  rw [this] at hS
  exact absurd hS (by decide)

/-- The decision problem accepts the encoding of `path`. -/
example : targetSetSelectionDec (bitEncode path) = true := by
  have hw : WellFormed path := by unfold WellFormed; decide
  simp [targetSetSelectionDec, bitDecode_bitEncode, hw, path_feasible]

/-- It rejects the encoding of the well-formed instance `apart`. -/
example : WellFormed apart ∧ targetSetSelectionDec (bitEncode apart) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [targetSetSelectionDec, bitDecode_bitEncode, apart_infeasible]

/-- Malformed: a threshold `0`, one threshold too few, or a bound above the number of
vertices. -/
example : ¬ WellFormed ((2, [], [0, 1], 1) : TargetSetSelectionInstance) ∧
    ¬ WellFormed ((2, [], [1], 1) : TargetSetSelectionInstance) ∧
    ¬ WellFormed ((2, [], [1, 1], 3) : TargetSetSelectionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : targetSetSelectionDec [true] = false := by
  have h : bitDecode (α := TargetSetSelectionInstance) [true] = none := rfl
  simp [targetSetSelectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TargetSetSelection
