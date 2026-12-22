/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Completeness from a complete neighborhood in a left-uniform group

A complete subset that is a neighborhood of the identity makes a left-uniform
 group complete. The additive theorem uses a neighborhood of zero. Full uniform
 groups are included through their stock left-uniform-group instance.

No commutativity, separation, norm or local compactness is required.
-/

public section

set_option autoImplicit false

open Filter
open scoped Topology Uniformity

namespace IsLeftUniformGroup

/-- A complete neighborhood of the identity makes a left-uniform group complete. No
 commutativity, separation or local compactness is required. -/
@[to_additive /-- A complete neighborhood of zero makes a left-uniform additive group
 complete. No commutativity, separation or local compactness is required. -/]
theorem completeSpace_of_isComplete_mem_nhds_one
    {G : Type*} [Group G] [UniformSpace G] [IsLeftUniformGroup G]
    {S : Set G} (hS : IsComplete S) (hS1 : S ∈ 𝓝 (1 : G)) :
    CompleteSpace G where
  complete {f} hf := by
    have : f.NeBot := hf.1
    obtain ⟨x, hx⟩ : ∃ x : G, ∀ᶠ y in f, x⁻¹ * y ∈ S := by
      rw [cauchy_iff_le, uniformity_eq_comap_inv_mul_nhds_one, ← tendsto_iff_comap] at hf
      exact hf.eventually_mem hS1 |>.curry.exists
    have hleft : IsUniformInducing (fun y : G => x * y) := by
      constructor
      rw [uniformity_eq_comap_inv_mul_nhds_one, comap_comap]
      change Filter.comap (fun p : G × G => (x * p.1)⁻¹ * (x * p.2)) (𝓝 1) =
        Filter.comap (fun p : G × G => p.1⁻¹ * p.2) (𝓝 1)
      congr 1
      funext p
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have htranslated : IsComplete ((fun y : G => x * y) '' S) :=
      hleft.isComplete_iff.mpr hS
    obtain ⟨l, _, hl⟩ := htranslated f hf (by
      apply le_principal_iff.mpr
      filter_upwards [hx] with y hy
      exact ⟨x⁻¹ * y, hy, mul_inv_cancel_left x y⟩)
    exact ⟨l, hl⟩

end IsLeftUniformGroup
