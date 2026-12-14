/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleMinded

@[expose] public section

/-!
# Identifying a single-minded valuation from a table

A request and a scalar describe a valuation on every bundle. The zero valuation can be
represented by any requested bundle; away from zero the table determines both coordinates.
Compare Blumrosen and Nisan, *Combinatorial auctions*, in *Algorithmic Game Theory*
(Cambridge University Press, 2007), §11.2 (single-minded bidders) and Exercise 11.2
(the explicit table representation).
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleMinded

/-- Two succinct single-minded reports induce exactly the same explicit valuation table iff
both values vanish, or both the requests and the values coincide. -/
theorem value_eq_value_iff {G : Type*} (S T : Finset G) (v w : ℝ) :
    value S v = value T w ↔ (v = 0 ∧ w = 0) ∨ (S = T ∧ v = w) := by
  classical
  constructor
  · intro h
    have hs := congrFun h S
    have ht := congrFun h T
    rw [value_of_subset (Finset.Subset.refl S)] at hs
    rw [value_of_subset (Finset.Subset.refl T)] at ht
    by_cases hTS : T ⊆ S <;> by_cases hST : S ⊆ T
    · exact Or.inr ⟨Finset.Subset.antisymm hST hTS, hs.trans (value_of_subset hTS)⟩
    · rw [value_of_subset hTS] at hs
      rw [value_of_not_subset hST] at ht
      exact Or.inl ⟨hs.trans ht.symm, ht.symm⟩
    · rw [value_of_not_subset hTS] at hs
      rw [value_of_subset hST] at ht
      exact Or.inl ⟨hs, ht.symm.trans hs⟩
    · exact Or.inl ⟨hs.trans (value_of_not_subset hTS), ht.symm.trans (value_of_not_subset hST)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · funext A
      simp [value]
    · rfl

end MathlibExt.GameTheory.MechanismDesign.SingleMinded
