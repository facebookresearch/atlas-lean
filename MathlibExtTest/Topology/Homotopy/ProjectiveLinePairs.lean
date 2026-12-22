/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.ProjectiveLinePairs
import Mathlib.Tactic

noncomputable section
open ProjectiveCoincidence Topology
open scoped LinearAlgebra.Projectivization unitInterval
variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace B]
local notation "P" => ℙ ℝ E
local notation "D" => {p : P × P // Prod.fst p ≠ Prod.snd p}

-- For a moving pair of disjoint line assignments, the orthogonalization is a homotopy
-- *over the first assignment*. It preserves values already orthogonal even at intermediate times.
example (F : C(B, D)) : ∃ G : C(B, D), ∃ H : F.Homotopy G,
    (∀ b, (G b).val.2.submodule ≤ (F b).val.1.submoduleᗮ) ∧
    (∀ t b, (H (t, b)).val.1 = (F b).val.1) ∧
    ∀ b, (F b).val.2.submodule ≤ (F b).val.1.submoduleᗮ → ∀ t, H (t, b) = F b := by
  let G := straighten.comp ((ContinuousMap.const B (1 : I)).prodMk F)
  let H : F.Homotopy G :=
    { toFun := fun z ↦ straighten (z.1, F z.2)
      continuous_toFun := straighten.continuous.comp
        (continuous_fst.prodMk (F.continuous.comp continuous_snd))
      map_zero_left b := (orthogonal_retract (F b)).1
      map_one_left _ := rfl }
  exact ⟨G, H, fun b ↦ (orthogonal_retract (F b)).2.1,
    fun t b ↦ straighten_fst (F b) t, fun b ↦ (orthogonal_retract (F b)).2.2.1⟩

-- Start the second line at u+w, with u along the first line and w orthogonal to it.
-- The terminal second line is exactly the span of w, not the span of u or a chosen sign.
example (p : D) (u w : E) (hu : u ∈ p.val.1.submodule) (hw : w ∈ p.val.1.submoduleᗮ)
    (hne : u + w ≠ 0) (h : Projectivization.mk ℝ (u + w) hne = p.val.2) :
    ∃ hn : w ≠ 0, (straighten (1, p)).val.2 = Projectivization.mk ℝ w hn := by
  obtain ⟨hn, eq⟩ := straighten_mk p 1 (u + w) hne h
  have a : p.val.1.submodule.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr hu
  have b := (Submodule.starProjection_apply_eq_zero_iff p.val.1.submodule).mpr hw
  have c : u + w - ((1 : I) : ℝ) • p.val.1.submodule.starProjection (u + w) = w := by
    rw [map_add, a, b, add_zero]; change u + w - (1 : ℝ) • u = w; simp
  exact ⟨c ▸ hn, eq.trans (by congr 1)⟩

end
