/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.InnerProductSpace.InvariantInnerProduct

@[expose] public section

open LinearMap.BilinForm

namespace MathlibExtTest.Analysis.InnerProductSpace.InvariantInnerProduct

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- The group of automorphisms of `ℝ²` preserving the Euclidean inner product (the orthogonal
-- group) is compact.
example : IsCompact (isometryUnits (innerₗ Plane) : Set (Plane →L[ℝ] Plane)ˣ) :=
  isCompact_isometryUnits (innerₗ Plane) fun v hv => by
    simpa using real_inner_self_pos.mpr hv

-- Any subgroup of the orthogonal group has compact closure.
example (H : Subgroup (Plane →L[ℝ] Plane)ˣ) (hH : H ≤ isometryUnits (innerₗ Plane)) :
    IsCompact (closure (H : Set (Plane →L[ℝ] Plane)ˣ)) :=
  isCompact_closure_of_le_isometryUnits (innerₗ Plane) (fun v hv => by
    simpa using real_inner_self_pos.mpr hv) hH

-- Edge case: the trivial subgroup preserves an inner product (it is finite).
example : ∃ B : LinearMap.BilinForm ℝ Plane, B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
    (⊥ : Subgroup (Plane →L[ℝ] Plane)ˣ) ≤ B.isometryUnits :=
  Subgroup.exists_isSymm_le_isometryUnits_of_finite ⊥

/-- Multiplication by `2` on `ℝ`, as a unit of `ℝ →L[ℝ] ℝ`. -/
noncomputable def doubling : (ℝ →L[ℝ] ℝ)ˣ where
  val := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  inv := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  val_inv := by ext; norm_num
  inv_val := by ext; norm_num

-- A non-example: the whole group of units of `ℝ →L[ℝ] ℝ` contains `x ↦ 2 x`, which preserves no
-- inner product, so its closure is not compact.
example : ¬ IsCompact (closure ((⊤ : Subgroup (ℝ →L[ℝ] ℝ)ˣ) : Set (ℝ →L[ℝ] ℝ)ˣ)) := by
  rw [← Subgroup.exists_isSymm_le_isometryUnits_iff_isCompact_closure]
  rintro ⟨B, -, hpos, hinv⟩
  have h := mem_isometryUnits_iff.mp (hinv (Subgroup.mem_top doubling)) 1 1
  have h1 := hpos 1 one_ne_zero
  have h2 : B ((doubling : ℝ →L[ℝ] ℝ) 1) ((doubling : ℝ →L[ℝ] ℝ) 1) = 4 * B 1 1 := by
    have e : (doubling : ℝ →L[ℝ] ℝ) 1 = (2 : ℝ) • (1 : ℝ) := by simp [doubling]
    rw [e, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  linarith

-- The same criterion with the closure taken in the endomorphism space.
example (H : Subgroup (Plane →L[ℝ] Plane)ˣ)
    (hH : IsCompact (closure (Units.val '' (H : Set (Plane →L[ℝ] Plane)ˣ)))) :
    IsCompact (closure (H : Set (Plane →L[ℝ] Plane)ˣ)) :=
  (Subgroup.isCompact_closure_iff_isCompact_closure_image_val H).mpr hH

example (H : Subgroup (Plane →L[ℝ] Plane)ˣ)
    (hH : IsCompact (closure (Units.val '' (H : Set (Plane →L[ℝ] Plane)ˣ)))) :
    ∃ B : LinearMap.BilinForm ℝ Plane, B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      H ≤ B.isometryUnits :=
  (Subgroup.exists_isSymm_le_isometryUnits_iff_isCompact_closure_image_val H).mpr hH

-- Conversely, a subgroup of the orthogonal group has compact closure in the endomorphism space.
example (H : Subgroup (Plane →L[ℝ] Plane)ˣ) (hH : H ≤ isometryUnits (innerₗ Plane)) :
    IsCompact (closure (Units.val '' (H : Set (Plane →L[ℝ] Plane)ˣ))) :=
  (Subgroup.exists_isSymm_le_isometryUnits_iff_isCompact_closure_image_val H).mp
    ⟨innerₗ Plane, ⟨fun x y => real_inner_comm y x⟩, fun v hv => by
      simpa using real_inner_self_pos.mpr hv, hH⟩

-- Membership in the isometry group is a `simp` lemma.
example (u : (Plane →L[ℝ] Plane)ˣ) (hu : ∀ x y : Plane,
    inner ℝ ((u : Plane →L[ℝ] Plane) x) ((u : Plane →L[ℝ] Plane) y) = inner ℝ x y) :
    u ∈ isometryUnits (innerₗ Plane) := by
  simpa using hu

example (H : Subgroup (Plane →L[ℝ] Plane)ˣ) (hH : IsCompact (H : Set (Plane →L[ℝ] Plane)ˣ)) :
    ∃ B : LinearMap.BilinForm ℝ Plane, B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      H ≤ B.isometryUnits :=
  Subgroup.exists_isSymm_le_isometryUnits_of_isCompact H hH

end MathlibExtTest.Analysis.InnerProductSpace.InvariantInnerProduct
