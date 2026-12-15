/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.Symmetry.AmmoniaC3v
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Axis and standard components of the ammonia Cartesian representation

## i. Overview

For the ideal pyramidal geometry in `AmmoniaC3v`, the fixed axis is `(1,1,1)`.
The coordinate mean splits a Cartesian vector into that axis and the plane of
coordinate sum zero. The construction acts on the existing internal-mode quotient
through its proved equivalence with two Cartesian permutation copies.

## ii. Key results

* `axisStandardEquiv_equivariant`: the Cartesian action splits as trivial plus standard.
* `standardSpace_finrank`: the standard plane has real dimension two.
* `internalAxisStandardEquiv_equivariant`: the internal quotient has two copies of this split.

## iii. Table of contents

* A. Coordinate sum and the invariant standard plane.
* B. The Cartesian axis/plane equivalence and its equivariance.
* C. Coordinates and the internal-mode quotient.

## iv. References

[Purdue University, *Vibrational Modes of Ammonia*][purdue-ammonia-vibrations]
illustrates the two `A1` modes and
two doubly degenerate `E` pairs. The exact linear equivalences here are derived for
the specified rational geometry. Irreducibility is a separate proof obligation.
-/

@[expose] public section

noncomputable section

namespace Chemistry.Symmetry.AmmoniaC3v

open scoped Matrix

/-! ## A. Coordinate sum and the invariant standard plane -/

/-- The real linear functional `v ↦ v₀ + v₁ + v₂` on Cartesian triples. -/
def coordinateSum : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v 0 + v 1 + v 2
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The coordinate mean `(v₀ + v₁ + v₂)/3` as a real linear functional. -/
def coordinateMean : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (1 / 3 : ℝ) • coordinateSum

/-- Every coordinate permutation preserves the sum of a Cartesian vector's coordinates. -/
lemma coordinateSum_invariant (g : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    coordinateSum (cartesianRepresentation g v) = coordinateSum v := by
  rw [cartesianRepresentation_apply]
  change v (g.symm 0) + v (g.symm 1) + v (g.symm 2) = v 0 + v 1 + v 2
  simpa only [Fin.sum_univ_three] using Equiv.sum_comp g.symm v

/-- Every coordinate permutation preserves the coordinate mean. -/
lemma coordinateMean_invariant (g : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    coordinateMean (cartesianRepresentation g v) = coordinateMean v := by
  change (1 / 3 : ℝ) * coordinateSum (cartesianRepresentation g v) =
    (1 / 3 : ℝ) * coordinateSum v
  rw [coordinateSum_invariant]

/-- The invariant real plane of Cartesian vectors satisfying `v₀ + v₁ + v₂ = 0`. -/
def standardSubrepresentation : Subrepresentation cartesianRepresentation where
  toSubmodule := LinearMap.ker coordinateSum
  apply_mem_toSubmodule g v hv := by
    change coordinateSum (cartesianRepresentation g v) = 0
    rw [coordinateSum_invariant]
    exact hv

/-- The coordinate-sum-zero plane for the specified Cartesian action. -/
abbrev StandardSpace := standardSubrepresentation.toSubmodule

/-- The restriction of the Cartesian permutation action to the coordinate-sum-zero plane. -/
def standardRepresentation : Representation ℝ (Equiv.Perm (Fin 3)) StandardSpace :=
  standardSubrepresentation.toRepresentation

/-- Adding a constant axis vector to a sum-zero vector has that constant coordinate mean. -/
lemma coordinateMean_axis_add (c : ℝ) (v : StandardSpace) :
    coordinateMean (fun k => c + v.val k) = c := by
  have hv : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
  change (1 / 3 : ℝ) * ((c + v.val 0) + (c + v.val 1) + (c + v.val 2)) = c
  linarith

/-! ## B. The Cartesian axis/plane equivalence and its equivariance -/

/-- The equivalence `v ↦ (mean(v), v - mean(v)·(1,1,1))`, with inverse
`(c,w) ↦ c·(1,1,1) + w`, from Cartesian triples to an axis coordinate and a sum-zero vector. -/
def axisStandardEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (ℝ × StandardSpace) where
  toFun v := (coordinateMean v, ⟨fun k => v k - coordinateMean v, by
    change (v 0 - coordinateMean v) + (v 1 - coordinateMean v) +
      (v 2 - coordinateMean v) = 0
    dsimp [coordinateMean, coordinateSum]
    ring⟩)
  invFun v := fun k => v.1 + v.2.val k
  left_inv v := by
    funext k
    change coordinateMean v + (v k - coordinateMean v) = v k
    ring
  right_inv v := by
    apply Prod.ext
    · exact coordinateMean_axis_add v.1 v.2
    · apply Subtype.ext
      funext k
      change v.1 + v.2.val k - coordinateMean (fun j => v.1 + v.2.val j) = v.2.val k
      rw [coordinateMean_axis_add]
      ring
  map_add' v w := by
    apply Prod.ext
    · exact coordinateMean.map_add v w
    · apply Subtype.ext
      funext k
      change v k + w k - coordinateMean (v + w) =
        (v k - coordinateMean v) + (w k - coordinateMean w)
      rw [map_add]
      ring
  map_smul' c v := by
    apply Prod.ext
    · exact coordinateMean.map_smul c v
    · apply Subtype.ext
      funext k
      change c * v k - coordinateMean (c • v) = c * (v k - coordinateMean v)
      simp only [map_smul, smul_eq_mul]
      ring

/-- For every coordinate permutation `g` and Cartesian vector `v`, the axis/plane
equivalence intertwines the Cartesian action with the product of the trivial real
axis representation and the restriction to the coordinate-sum-zero plane. -/
theorem axisStandardEquiv_equivariant (g : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) :
    axisStandardEquiv (cartesianRepresentation g v) =
      ((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation) g
        (axisStandardEquiv v) := by
  apply Prod.ext
  · exact coordinateMean_invariant g v
  · apply Subtype.ext
    funext k
    change cartesianRepresentation g v k - coordinateMean (cartesianRepresentation g v) =
      cartesianRepresentation g (fun j => v j - coordinateMean v) k
    rw [coordinateMean_invariant]
    simp only [cartesianRepresentation_apply, Function.comp_apply]

/-! ## C. Coordinates and the internal-mode quotient -/

/-- Sum-zero triples have coordinates `(v₀,v₁)`, with inverse `(x,y) ↦ (x,y,-x-y)`. -/
def standardCoordinatesEquiv : StandardSpace ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.val 0, v.val 1]
  invFun v := ⟨![v 0, v 1, -v 0 - v 1], by
    change v 0 + v 1 + (-v 0 - v 1) = 0
    ring⟩
  left_inv v := by
    apply Subtype.ext
    funext k
    have hv : v.val 0 + v.val 1 + v.val 2 = 0 := v.property
    fin_cases k
    · rfl
    · rfl
    · change -v.val 0 - v.val 1 = v.val 2
      linarith
  right_inv v := by ext k; fin_cases k <;> rfl
  map_add' v w := by ext k; fin_cases k <;> rfl
  map_smul' c v := by ext k; fin_cases k <;> rfl

/-- The real coordinate-sum-zero plane has dimension two. -/
lemma standardSpace_finrank : Module.finrank ℝ StandardSpace = 2 := by
  calc
    Module.finrank ℝ StandardSpace = Module.finrank ℝ (Fin 2 → ℝ) :=
      standardCoordinatesEquiv.finrank_eq
    _ = 2 := by simp

/-- The existing ammonia internal-mode quotient is linearly equivalent to two copies
of an axis coordinate and a coordinate-sum-zero Cartesian vector. -/
def internalAxisStandardEquiv (mN mH : ℝ) :
    InternalModeSpace (masses mN mH) positions ≃ₗ[ℝ]
      ((ℝ × StandardSpace) × (ℝ × StandardSpace)) :=
  (internalCartesianEquiv mN mH).trans (axisStandardEquiv.prodCongr axisStandardEquiv)

/-- For all real nitrogen and common hydrogen masses, every coordinate permutation
intertwines the existing internal-mode quotient action with two copies of the product
of a trivial real axis and the coordinate-sum-zero Cartesian subrepresentation.
The molecule has nitrogen at the origin and hydrogens at `e₀,e₁,e₂`; the quotient
removes rigid translations and infinitesimal rotations. The Cartesian action is
`w ↦ w ∘ g.symm` and the nuclear action fixes nitrogen and permutes hydrogen labels.

Source: [Purdue University, *Vibrational Modes of Ammonia*][purdue-ammonia-vibrations]
illustrates the two A1 and two E pairs. The exact axis/plane splitting of this
rational model's quotient representation is derived here. -/
theorem internalAxisStandardEquiv_equivariant (mN mH : ℝ) (g : Equiv.Perm (Fin 3))
    (v : InternalModeSpace (masses mN mH) positions) :
    internalAxisStandardEquiv mN mH (internalRepresentation mN mH g v) =
      (((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation).prod
        ((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation)) g
        (internalAxisStandardEquiv mN mH v) := by
  change
    (axisStandardEquiv
        (internalCartesianEquiv mN mH (internalRepresentation mN mH g v)).1,
      axisStandardEquiv
        (internalCartesianEquiv mN mH (internalRepresentation mN mH g v)).2) =
    (((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation) g
        (axisStandardEquiv (internalCartesianEquiv mN mH v).1),
      ((Representation.trivial ℝ (Equiv.Perm (Fin 3)) ℝ).prod standardRepresentation) g
        (axisStandardEquiv (internalCartesianEquiv mN mH v).2))
  rw [internalCartesianEquiv_equivariant]
  exact Prod.ext (axisStandardEquiv_equivariant g _) (axisStandardEquiv_equivariant g _)

end Chemistry.Symmetry.AmmoniaC3v
