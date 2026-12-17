/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FunctionalDependencies

/-! # Agreement-set checks for Armstrong relations -/

namespace Cslib.Databases.ArmstrongAgreementTests

private def allFromEmpty : Finset (FD (Fin 1)) := {⟨∅, Finset.univ⟩}

-- The empty relation realizes full closure via an empty intersection, with no pair of rows.
example : ∀ f : FD (Fin 1),
    f.HoldsIn (↑(∅ : Finset (Fin 1 → Bool)) : Set (Fin 1 → Bool)) ↔ Entails allFromEmpty f := by
  apply (armstrong_iff_intersections_of_agreement_sets allFromEmpty (∅ : Finset (Fin 1 → Bool))).mpr
  intro X
  have hfull : attrClosure allFromEmpty X = Finset.univ := by
    refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
    have hmem : (⟨∅, Finset.univ⟩ : FD (Fin 1)) ∈ allFromEmpty := by simp [allFromEmpty]
    exact rhs_subset_attrClosure hmem (Finset.empty_subset _)
  rw [hfull]
  constructor
  · intro h
    subst X
    exact ⟨∅, by simp, by simp⟩
  · rintro ⟨G, hG, hrepr⟩
    refine Finset.Subset.antisymm ?_ (Finset.subset_univ _)
    intro a _
    apply (hrepr a).mpr
    intro Y hYG
    obtain ⟨u, hu, -, -, -⟩ := hG Y hYG
    exact (Finset.notMem_empty u hu).elim

private def singletonRow : Finset (Fin 1 → Bool) := {fun _ => false}

-- With no FDs the empty attribute set is closed, but a single row never separates attributes.
example : ¬ (∀ f : FD (Fin 1), f.HoldsIn (↑singletonRow : Set (Fin 1 → Bool)) ↔
    Entails (∅ : Finset (FD (Fin 1))) f) := by
  intro harm
  have hfix : attrClosure (∅ : Finset (FD (Fin 1))) ∅ = ∅ := by decide
  obtain ⟨G, hG, hX⟩ := ((armstrong_iff_intersections_of_agreement_sets ∅ singletonRow).mp
    harm ∅).mp hfix
  have hall : ∀ Y ∈ G, (0 : Fin 1) ∈ Y := by
    intro Y hY
    obtain ⟨u, hu, v, hv, hag⟩ := hG Y hY
    have hu' : u = (fun _ : Fin 1 => false) := by simpa [singletonRow] using hu
    have hv' : v = (fun _ : Fin 1 => false) := by simpa [singletonRow] using hv
    exact (hag (0 : Fin 1)).mpr (by rw [hu', hv'])
  exact Finset.notMem_empty _ ((hX (0 : Fin 1)).mpr hall)

end Cslib.Databases.ArmstrongAgreementTests
