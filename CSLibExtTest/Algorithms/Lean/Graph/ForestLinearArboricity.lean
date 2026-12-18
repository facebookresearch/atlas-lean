/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ForestLinearArboricity
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Even and odd maximum degree, actual color classes, zero colors, and the cyclic boundary. -/

namespace SimpleGraph.ForestLinearArboricityTests

open MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition

private def four : LinearArboricityTwoRecognitionInstance := (5, [(0,1),(2,0),(0,3),(4,0)])
private def five : LinearArboricityTwoRecognitionInstance := (6, [(1,0),(0,2),(0,3),(4,0),(0,5)])

private theorem four_eq : Graph four = starGraph (0 : Fin 5) := by
  ext u v; exact (by decide : ∀ a b : Fin 5,
    (a ≠ b ∧ ((a.val,b.val) ∈ four.2 ∨ (b.val,a.val) ∈ four.2)) ↔ (starGraph 0).Adj a b) u v
private theorem five_eq : Graph five = starGraph (0 : Fin 6) := by
  ext u v; exact (by decide : ∀ a b : Fin 6,
    (a ≠ b ∧ ((a.val,b.val) ∈ five.2 ∨ (b.val,a.val) ∈ five.2)) ↔ (starGraph 0).Adj a b) u v

-- On the four-leaf star one possible partition consists of the two paths 1–0–2
-- and 3–0–4. Both are allowed to use the center; only the edges must be disjoint.
private def half (i : Fin 2) : SimpleGraph (Fin 5) := fromRel (fun a b =>
  a = 0 ∧ b ≠ 0 ∧ ((i = 0 ∧ b ≤ 2) ∨ (i = 1 ∧ 2 < b)))
private instance (i : Fin 2) : DecidableRel (half i).Adj := fun a b =>
  decidable_of_iff _ (fromRel_adj _ a b).symm

private theorem halves : (starGraph (0 : Fin 5)).IsLinearForestPartition half := by
  have sub (i : Fin 2) : half i ≤ starGraph (0 : Fin 5) :=
    fun a b h => (by decide : ∀ i a b, (half i).Adj a b → (starGraph (0 : Fin 5)).Adj a b) i a b h
  refine ⟨fun i => ⟨(isTree_starGraph (0 : Fin 5)).isAcyclic.anti (sub i), ?_⟩, sub, ?_⟩
  · intro v
    convert (by decide : ∀ i v, (half i).degree v ≤ 2) i v using 2
  · intro a b hit
    have exactly := (by decide : ∀ a b : Fin 5, (starGraph 0).Adj a b →
      ((half 0).Adj a b ∧ ¬(half 1).Adj a b) ∨ ((half 1).Adj a b ∧ ¬(half 0).Adj a b)) a b hit
    rcases exactly with ⟨yes,no⟩ | ⟨yes,no⟩
    · refine ⟨0, yes, fun i hi => ?_⟩
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
      · rfl
      · exact (no hi).elim
    · refine ⟨1, yes, fun i hi => ?_⟩
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
      · exact (no hi).elim
      · rfl

example : LinearArboricityTwoRecognitionFeasible four := by
  apply (feasible_iff_two_classes four).mpr
  rw [four_eq]; exact ⟨half, halves⟩

-- One more leaf forces three classes, and fails the existing two-class decision predicate.
example : IsLeast {k : ℕ | ∃ F : Fin k → SimpleGraph (Fin 6),
    (starGraph (0 : Fin 6)).IsLinearForestPartition F} 3 ∧
    ¬ LinearArboricityTwoRecognitionFeasible five := by
  have ac := (isTree_starGraph (0 : Fin 6)).isAcyclic
  refine ⟨ac.isLeast_linearArboricity, ?_⟩
  intro feasible
  obtain ⟨F,hF⟩ := (feasible_iff_two_classes five).mp feasible
  rw [five_eq] at hF
  change (starGraph (0 : Fin 6)).IsLinearForestPartition F at hF
  exact (by decide : ¬ (starGraph (0 : Fin 6)).degree 0 ≤ 4) (hF.degree_le 0)

end SimpleGraph.ForestLinearArboricityTests
