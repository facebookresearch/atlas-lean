/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SiphonPersistence
import Mathlib.Analysis.Calculus.MeanValue

/-! # Persistence checks for a one-species network with no reactions -/

open Filter Set
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

private def network : ReactionNetwork Unit Empty := ⟨Empty.elim, Empty.elim⟩

private def rates (_ : Unit → ℝ) (r : Empty) : ℝ := r.elim

private theorem admissible : IsAdmissibleRate network rates where
  analytic := ⟨univ, isOpen_univ, subset_univ _, fun r => nomatch r⟩
  reactants := fun r => nomatch r
  monotone := fun r => nomatch r
  zero_of_reactant_zero := fun r => nomatch r
  pos_of_reactants_pos := fun r => nomatch r

private theorem one_semiflow : IsPSemiflow network fun _ => 1 := by
  apply (isPSemiflow_iff network _).mpr
  refine ⟨fun _ => zero_le_one, ?_, fun r => nomatch r⟩
  intro h
  exact one_ne_zero (congrFun h ())

private theorem conservative : IsConservative network :=
  one_semiflow.isConservative network fun _ => zero_lt_one

private theorem siphon_iff_univ (Z : Finset Unit) : IsSiphon network Z ↔ Z = Finset.univ := by
  rw [isSiphon_iff_reaction_closed]
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩
    apply Finset.eq_univ_of_forall
    intro j
    rwa [Subsingleton.elim j i]
  · rintro rfl
    exact ⟨⟨(), Finset.mem_univ _⟩, fun r => nomatch r⟩

private theorem zero_field (x : Unit → ℝ) : field network rates x = 0 := by
  funext j
  rw [field_apply]
  simp

-- This network has a global solution from the positive state 2.
example : IsSolution network rates (fun _ => 2) (fun _ _ => 2) := by
  refine (isSolution_iff network rates _ _).mpr ⟨rfl, fun t _ => ⟨fun _ => by norm_num, ?_⟩⟩
  rw [zero_field]
  exact hasDerivWithinAt_const t _ _

-- Independent check: any solution is constant, so its only limit point is its initial state.
example : IsPersistent network rates := by
  apply (isPersistent_iff network rates).mpr
  intro x₀ hx₀ φ hφ y hy j
  obtain ⟨hstart, htraj⟩ := (isSolution_iff network rates x₀ φ).mp hφ
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt φ 0 (Ici 0) t :=
    (htraj t ht).2.congr_deriv (zero_field _)
  have hcont : ContinuousOn φ (Ici 0) := fun u hu => (hd u hu).continuousWithinAt
  have hc (t : ℝ) (ht : 0 ≤ t) : φ t = x₀ :=
    (constant_of_has_deriv_right_zero (hcont.mono Icc_subset_Ici_self)
      (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.mpr hu.1)) t ⟨ht, le_rfl⟩).trans hstart
  have heq : y ∈ {x₀} := isClosed_singleton.mem_of_mapClusterPt hy
    ((eventually_ge_atTop 0).mono fun t ht => hc t ht)
  simpa only [mem_singleton_iff.mp heq] using hx₀ j

-- Public API client at the same concrete network, using the directly checked hypotheses.
example : IsPersistent network rates :=
  isPersistent_of_siphon network admissible conservative fun Z hZ =>
    ⟨fun _ => 1, one_semiflow, fun j _ => (siphon_iff_univ Z).mp hZ ▸ Finset.mem_univ j⟩
