/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.DualVCDimension

/-! Boundary and transfer tests for dual and pullback shattering. -/

open Cslib.MachineLearning.PACLearning

namespace CSLibExtTest.MachineLearning.PACLearning.DualVCDimension

-- Even the full Boolean class cannot shatter two points identified by the map.
example : ¬ SetShatters
    ((fun g : Bool → Bool => g ∘ (fun _ : Bool => false)) '' Set.univ) Set.univ := by
  intro h
  exact Bool.false_ne_true (h.of_pullback.1 (Set.mem_univ false) (Set.mem_univ true) rfl)

private def idClass : ConceptClass Bool Bool := {id}

private def idConcept : idClass := ⟨id, rfl⟩

private theorem idClass_bound (T : Finset Bool) (hT : SetShatters idClass ↑T) : T.card ≤ 0 := by
  obtain ⟨f, hf, hfull⟩ := hT ↑T (fun _ h => h)
  obtain ⟨g, hg, hempty⟩ := hT ∅ (Set.empty_subset _)
  have hf' : f = id := Set.mem_singleton_iff.mp hf
  have hg' : g = id := Set.mem_singleton_iff.mp hg
  subst f
  subst g
  have h : (↑T : Set Bool) = ∅ := hfull.symm.trans hempty
  have hT_empty : T = ∅ := Finset.coe_injective (by simpa only [Finset.coe_empty] using h)
  simp [hT_empty]

-- The constant map is injective on the restricted singleton. Transferring
-- its pullback shattering shows the dual reaches the bound at `d = 0`.
example : SetShatters (evaluationDual idClass) ↑({idConcept} : Finset idClass) := by
  classical
  let φ : Bool → idClass := fun _ => idConcept
  have h : SetShatters ((fun g : idClass → Bool => g ∘ φ) '' evaluationDual idClass)
      ({true} : Set Bool) := by
    intro U hU
    let b := decide (true ∈ U)
    refine ⟨_, ⟨fun c : idClass => c.val b, ⟨b, rfl⟩, rfl⟩, ?_⟩
    ext t
    change (b = true ∧ t ∈ ({true} : Set Bool)) ↔ t ∈ U
    simp only [b, decide_eq_true_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨ht, he⟩ => he.symm ▸ ht, fun ht => ⟨hU ht ▸ ht, hU ht⟩⟩
  simpa only [φ, Set.image_singleton, Finset.coe_singleton] using h.of_pullback.2

example {S : Finset idClass} (hS : SetShatters (evaluationDual idClass) ↑S) : S.card < 2 := by
  simpa using hS.card_lt_of_evaluationDual idClass_bound

end CSLibExtTest.MachineLearning.PACLearning.DualVCDimension
