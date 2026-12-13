/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ProgramSynthesis.ICE
import Mathlib.Data.Set.Finite.Lemmas

/-! Tests distinguishing targets, samples, and hypothesis classes in ICE learning. -/

namespace Cslib.ProgramSynthesis.ICE.Tests

-- A two-edge path from the positive to the negative state forces a contradiction, but
-- each of the two individual implications by itself can be satisfied.
example : let R : Set (ℕ × ℕ) := {(0, 1), (1, 2)}
    (¬ ∃ H, Fits {0} {2} R H) ∧ Fits {0} {2} {(0, 1)} {0, 1} ∧ Fits {0} {2} {(1, 2)} {0} := by
  dsimp only
  constructor
  · rintro ⟨H, h⟩
    have h0 := h.1 (Set.mem_singleton 0)
    have h1 := h.2.2 0 1 (by simp) h0
    have h2 := h.2.2 1 2 (by simp) h1
    exact Set.eq_empty_iff_forall_notMem.mp h.2.1 2 ⟨rfl, h2⟩
  · constructor <;> simp [Fits, Prod.ext_iff]

-- Coincident endpoints need no edge: the length-zero path already obstructs a solution.
example : ¬ ∃ H, Fits ({7} : Set ℕ) {7} ∅ H := by
  intro sol
  have d := (fits_iff_hull_disjoint ({7} : Set ℕ) {7} ∅).1.mp sol
  exact Set.disjoint_left.mp d ⟨7, rfl, .refl⟩ rfl

-- The bound of one example per candidate is sharp here. To refute both singleton
-- candidates using positive evidence only, the sample must contain both Boolean states.
open Classical in
example (E : Finset Bool) (refutes : ¬ ∃ H ∈ ({({false} : Set Bool), {true}} : Finset (Set Bool)),
    Fits E ∅ ∅ H) : E.card = 2 := by
  have both (b : Bool) : b ∈ E := by
    by_contra missing
    apply refutes
    refine ⟨{!b}, ?_, ?_, by simp, by simp⟩
    · cases b <;> simp
    · intro a ha
      change a = !b
      cases a <;> cases b <;> simp_all
  rw [Finset.eq_univ_of_forall both, Finset.card_univ, Fintype.card_bool]

-- With no negative states there is no path obstruction, yet the restricted class fails.
-- The finite-class theorem supplies a simultaneous two-item-or-smaller refutation.
open Classical in
example : let K : Finset (Set Bool) := {{false}, {true}}
    ∃ E C : Finset Bool, ∃ I : Finset (Bool × Bool), IsSubsample (Set.univ : Set Bool) ∅ ∅ E C I ∧
      (¬∃ H ∈ K, Fits E C I H) ∧ E.card + C.card + I.card ≤ K.card := by
  dsimp only
  apply (finite_class_refutation _ Set.univ ∅ ∅).mp
  rintro ⟨H, hH, ok⟩
  rcases Finset.mem_insert.mp hH with rfl | last
  · exact Bool.noConfusion (ok.1 (Set.mem_univ true) : true = false)
  · obtain rfl := Finset.mem_singleton.mp last
    exact Bool.noConfusion (ok.1 (Set.mem_univ false) : false = true)

-- A passing subsample is not the same as satisfying the entire target.
example : let pred := (iceSampleAndConsistency ℕ Set.univ {0} {2} {(0, 1), (1, 2)}).val
    pred.2.2 {0} {2} {(1, 2)} {0} ∧ ¬ pred.1 {0} := by
  dsimp [iceSampleAndConsistency, Fits, IsSubsample]
  simp [Prod.ext_iff]

-- Every finite sample of the all-positive natural numbers fits some *finite* hypothesis.
-- No finite hypothesis fits the full target: without a finite class the order of the
-- existential hypothesis and universal sample quantifiers cannot in general be reversed.
example : (∀ E C : Set ℕ, ∀ I : Set (ℕ × ℕ), IsSubsample Set.univ ∅ ∅ E C I →
    ∃ H : Set ℕ, H.Finite ∧ Fits E C I H) ∧
      ¬ ∃ H : Set ℕ, H.Finite ∧ Fits Set.univ ∅ ∅ H := by
  constructor
  · intro E C I h
    have c : C = ∅ := Set.subset_empty_iff.mp h.2.2.2.2.1
    have i : I = ∅ := Set.subset_empty_iff.mp h.2.2.2.2.2
    exact ⟨E, h.1, by simp [Fits, c, i]⟩
  · rintro ⟨H, fin, fits⟩
    exact Set.infinite_univ (fin.subset fits.1)

end Cslib.ProgramSynthesis.ICE.Tests
