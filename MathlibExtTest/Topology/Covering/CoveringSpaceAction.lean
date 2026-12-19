/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.CoveringSpaceAction
import Mathlib.Topology.Covering.Quotient

/-! # Tests for covering space actions -/

open MulAction Topology

namespace MathlibExtTest.CoveringSpaceAction

variable {G Y : Type*} [Group G] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

-- A group with one element acts by a covering space action: take `U` to be the whole space.
example [Subsingleton G] : IsCoveringSpaceAction G Y :=
  fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, fun g h hgh ↦ (hgh (Subsingleton.elim g h)).elim⟩

-- A covering space action is free: only the identity fixes a point.
theorem eq_one_of_smul_eq (h : IsCoveringSpaceAction G Y) {g : G} {y : Y} (hy : g • y = y) :
    g = 1 := by
  obtain ⟨U, -, hyU, hU⟩ := h y
  by_contra hg
  exact Set.disjoint_left.mp (hU hg) ⟨y, hyU, hy⟩ ⟨y, hyU, one_smul G y⟩

-- So an element other than the identity that fixes a point rules out a covering space action.
example {g : G} (hg : g ≠ 1) {y : Y} (hy : g • y = y) : ¬IsCoveringSpaceAction G Y :=
  fun h ↦ hg (eq_one_of_smul_eq h hy)

-- The orbit projection `Y → Y/G`, for the quotient topology, is one of Mathlib's quotient
-- covering maps exactly for a covering space action, whose neighbourhoods are open.
example : IsCoveringSpaceAction G Y ↔ IsQuotientCoveringMap (Quotient.mk (orbitRel G Y)) G := by
  constructor
  · intro h
    exact
      { __ := isQuotientMap_quotient_mk'
        apply_eq_iff_mem_orbit := Quotient.eq''
        disjoint := fun y ↦ by
          obtain ⟨U, hUo, hyU, hU⟩ := h y
          refine ⟨U, hUo.mem_nhds hyU, fun g hi ↦ ?_⟩
          by_contra hg
          obtain ⟨_, ⟨u, hu, rfl⟩, hgu⟩ := hi
          exact Set.disjoint_left.mp (hU hg) ⟨u, hu, rfl⟩ ⟨g • u, hgu, one_smul G _⟩ }
  · intro h y
    obtain ⟨U, hU, hUd⟩ := h.disjoint y
    refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU, fun g g' hgg' ↦ ?_⟩
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    change g' • b = g • a at hab
    apply hgg'
    have hba : (g'⁻¹ * g) • a = b := by rw [mul_smul, ← hab, inv_smul_smul]
    have : g'⁻¹ * g = 1 := hUd _ ⟨b, ⟨a, interior_subset ha, hba⟩, interior_subset hb⟩
    exact (inv_mul_eq_one.mp this).symm

end MathlibExtTest.CoveringSpaceAction
