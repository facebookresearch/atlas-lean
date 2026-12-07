/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel

/-!
# Graphs of maps between complementary subspaces

If `W` and `R` are complementary subspaces of `V` and `α : W → R` is linear, then the graph
`{w + α w | w ∈ W}` of `α` is again a complement of `R`. Graphs of such maps are exactly the
complements of `R`, so this is the easy half of the standard parametrization of complements.
-/

@[expose] public section

namespace Submodule

/-- The graph `{w + α w}` of a linear map `α : W → R` between complementary subspaces is a
complement of `R`. -/
theorem isCompl_map_subtype_add_subtype_comp {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (W R : Submodule K V) (hc : IsCompl W R)
    (α : W →ₗ[K] R) :
    IsCompl (Submodule.map (W.subtype + R.subtype.comp α) ⊤) R := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv_graph hv_R
    rw [Submodule.mem_map] at hv_graph
    obtain ⟨w, _, hw⟩ := hv_graph
    have hv_eq : v = (w : V) + (α w : V) := by
      change (W.subtype + R.subtype.comp α) w = v at hw
      simp [LinearMap.add_apply, LinearMap.comp_apply] at hw
      exact hw.symm
    have hw_R : (w : V) ∈ R := by
      have h : (w : V) = v - (α w : V) := by
        rw [hv_eq]; abel
      rw [h]; exact R.sub_mem hv_R (α w).2
    have hw_zero : (w : V) = 0 :=
      (Submodule.disjoint_def.mp hc.1) _ w.2 hw_R
    have wz : w = 0 := Subtype.ext hw_zero
    rw [hv_eq, hw_zero, wz, map_zero, Submodule.coe_zero, add_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    have hv : v ∈ W ⊔ R := by rw [hc.2.eq_top]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hv
    obtain ⟨w, hw_W, r, hr_R, hv_eq⟩ := hv
    apply Submodule.mem_sup.mpr
    refine ⟨(⟨w, hw_W⟩ : W).val + (α ⟨w, hw_W⟩ : R).val, ?_,
            r - (α ⟨w, hw_W⟩ : R).val, ?_, ?_⟩
    · apply Submodule.mem_map.mpr
      exact ⟨⟨w, hw_W⟩, Submodule.mem_top, by simp [LinearMap.add_apply, LinearMap.comp_apply]⟩
    · exact R.sub_mem hr_R (α ⟨w, hw_W⟩).2
    · change w + ↑(α ⟨w, hw_W⟩) + (r - ↑(α ⟨w, hw_W⟩)) = v
      rw [← hv_eq]; abel
end Submodule
