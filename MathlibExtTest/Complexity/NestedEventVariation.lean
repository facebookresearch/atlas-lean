/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NestedEventVariation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (p : Finset I → ℝ) (nn : ∀ s,0≤p s)
    (law : (∑ s,p s)=1) (A : Finset (Finset I)) (inc : ∀ s∈A,∀ t∈A,s⊆t ∨ t⊆s)
    (support : ∀ s∉A,p s=0) : let tv := fun q : Finset I → ℝ => (∑ s,|p s-q s|)/2
    IsLeast {v | ∃ C : Finset (Finset I),∃ q : Finset I → ℝ,
      (∀ s∈C,∀ t∈C,s⊆t ∨ t⊆s) ∧ ((∀ s,0≤q s) ∧ (∑ s,q s)=1 ∧ ∀ s∉C,q s=0) ∧ tv q=v} 0 := by
  intro tv
  obtain ⟨W,G,_,_,opt,_⟩ := nested_event_variation p nn law
  have mass : (∑ s∈A,p s)=1 := (sum_subset (subset_univ _) (fun s _ h => support s h)).trans law
  have lb := (G univ).2 ⟨A,by simp,inc,mass⟩
  obtain ⟨C,_,_,eq⟩ := (G univ).1
  have ub := (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun s _ _ => nn s)).trans_eq law
  have exactOne : W univ=1 := le_antisymm (eq ▸ ub) lb
  simpa [exactOne] using opt
