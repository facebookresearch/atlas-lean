/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.IntervalItinerary
import Mathlib.Tactic

open IntervalItinerary Set unitInterval Topology
noncomputable section

namespace IntervalItineraryTest

private abbrev a : I := ⟨1/3, by constructor <;> norm_num⟩
private abbrev b : I := ⟨2/3, by constructor <;> norm_num⟩
private lemma ab : a < b := by change (1/3 : ℝ) < 2/3; norm_num
private lemma b1 : b < 1 := by change (2/3 : ℝ) < 1; norm_num

private noncomputable def thirds {Y : Type*} (u v w : Y) (t : I) :=
  if t ≤ a then u else if t ≤ b then v else w

-- Exactly the four opens of the three-element chain, not the discrete topology on three labels.
example (S : Set (Fin 3)) :
    IsOpen[TopologicalSpace.coinduced (thirds 0 1 2) inferInstance] S ↔
      S = ∅ ∨ S = {2} ∨ S = {1, 2} ∨ S = univ := by
  rw [isOpen_coinduced, show IsOpen (thirds 0 1 2 ⁻¹' S) ↔ _ from three_pieces a b ab b1 0 1 2 S]
  constructor
  · rintro ⟨h, k⟩
    by_cases h0 : 0 ∈ S
    · right; right; right; ext i; fin_cases i <;> simp_all
    by_cases h1 : 1 ∈ S
    · right; right; left; ext i; fin_cases i <;> simp_all
    by_cases h2 : 2 ∈ S
    · right; left; ext i; fin_cases i <;> simp_all
    · left; ext i; fin_cases i <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;> decide

-- Reusing the first label on the last cell forces both membership implications.
example : TopologicalSpace.coinduced (thirds false true false) inferInstance = ⊤ := by
  ext S; rw [isOpen_coinduced, TopologicalSpace.isOpen_top_iff]
  rw [show IsOpen (thirds false true false ⁻¹' S) ↔ _ from three_pieces a b ab b1 _ _ _ S]
  constructor
  · rintro ⟨h, k⟩
    by_cases ht : true ∈ S
    · right; ext x; cases x <;> simp_all
    · left; ext x; cases x <;> simp_all
  · rintro (rfl | rfl) <;> simp

-- A surjective continuous finite-step map to the same indiscrete target need not be quotient.
example : let _ : TopologicalSpace Bool := ⊤
    ∃ f : I → Bool, Continuous f ∧ Function.Surjective f ∧ FiniteStep f ∧ ¬ IsQuotientMap f := by
  classical
  let _ : TopologicalSpace Bool := ⊤
  let f (t : I) : Bool := decide (t = 1)
  refine ⟨f, continuous_top, ?_, ?_, ?_⟩
  · intro x; cases x
    · exact ⟨0, by simp [f]⟩
    · exact ⟨1, by simp [f]⟩
  · refine ⟨{ContinuousMap.id I}, fun t ↦ ⟨_, Finset.mem_singleton_self _, t, rfl⟩, ?_⟩
    intro e he; obtain rfl := Finset.mem_singleton.mp he
    exact ⟨strictMono_id, false, fun t ht ↦ by simp [f, ht.2.ne]⟩
  · intro h
    have hf : f ⁻¹' {false} = {1}ᶜ := by ext t; simp [f]
    have ho := ((isCoinducing_iff.mp h.isCoinducing) {false}).mp
      (hf ▸ isOpen_compl_singleton)
    rcases (TopologicalSpace.isOpen_top_iff _).mp ho with h | h
    · have := Set.ext_iff.mp h false; simp at this
    · have := Set.ext_iff.mp h true; simp at this

-- The ordinary discrete two-point space cannot occur at all.
example : ¬ ∃ f : I → Bool, IsQuotientMap f ∧ FiniteStep f := by
  intro h
  have := (realization_iff Bool).mpr h
  have he := (isClopen_discrete ({true} : Set Bool)).eq_univ ⟨true, rfl⟩
  have := Set.ext_iff.mp he false; simp at this

end IntervalItineraryTest
