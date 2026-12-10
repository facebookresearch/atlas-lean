/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Algebra.Tower

/-!
# Ground-ring restriction and ascent of native derivations

In a tower R → k → A, a native k-derivation restricts to an R-derivation.
The image consists exactly of the R-derivations annihilating the k-image.
This is the kernel of Mathlib's native precomposition with k → A. The
inverse derives k-linearity from Leibniz and that actual vanishing condition.
The resulting equivalence and coefficient-map square retain the original
function, with no split algebra or derivation-classification premise.
-/

@[expose] public noncomputable section

universe uR uk uA uM uN

namespace Derivation

variable {R : Type uR} {k : Type uk} {A : Type uA} {M : Type uM}
  [CommSemiring R] [CommSemiring k] [CommSemiring A] [AddCommMonoid M]
  [Algebra R k] [Algebra k A] [Algebra R A] [IsScalarTower R k A]
  [Module A M] [Module k M] [Module R M]
  [IsScalarTower k A M] [IsScalarTower R k M] [IsScalarTower R A M]

/-- Native restriction of the ground ring, as an A-linear map of derivations. -/
def restrictGroundLinearMap : Derivation k A M →ₗ[A] Derivation R A M where
  toFun d := d.restrictScalars R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction retains the literal original function. -/
@[simp]
theorem restrictGroundLinearMap_apply (d : Derivation k A M) (x : A) :
    restrictGroundLinearMap (R := R) d x = d x := rfl

/-- The native precomposition kernel records precisely the larger-ground vanishing condition. -/
def groundRestrictionKernel : Submodule A (Derivation R A M) :=
  (Derivation.compAlgebraMapL R k A M).ker

/-- Kernel membership is literal vanishing on the original structural k-image. -/
theorem mem_groundRestrictionKernel (d : Derivation R A M) :
    d ∈ groundRestrictionKernel (R := R) (k := k) (A := A) (M := M) ↔
      ∀ c : k, d (algebraMap k A c) = 0 := by
  change d.compAlgebraMap k = 0 ↔ _
  constructor
  · intro h c
    have hc := Derivation.congr_fun h c
    exact hc
  · intro h
    apply Derivation.ext
    intro c
    exact h c

/-- Leibniz and vanishing on the original k-image derive the actual k-linearity. -/
def ascendGround (d : Derivation R A M)
    (h : ∀ c : k, d (algebraMap k A c) = 0) : Derivation k A M where
  toFun := d
  map_add' := d.map_add
  map_smul' c x := by
    change d (algebraMap k A c * x) = c • d x
    rw [d.leibniz, h c, smul_zero, add_zero]
    exact IsScalarTower.algebraMap_smul A c (d x)
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

/-- Ascent retains the original derivation value. -/
@[simp]
theorem ascendGround_apply (d : Derivation R A M)
    (h : ∀ c : k, d (algebraMap k A c) = 0) (x : A) : ascendGround d h x = d x := rfl

/-- Restricting the actual ascended derivation recovers the original R-derivation. -/
@[simp]
theorem restrictGroundLinearMap_ascendGround (d : Derivation R A M)
    (h : ∀ c : k, d (algebraMap k A c) = 0) :
    restrictGroundLinearMap (R := R) (ascendGround d h) = d := by
  apply Derivation.ext
  intro x
  rfl

/-- The original restricted derivation lies in the native structural precomposition kernel. -/
theorem restrictGroundLinearMap_mem (d : Derivation k A M) :
    restrictGroundLinearMap (R := R) d ∈
      groundRestrictionKernel (R := R) (k := k) (A := A) (M := M) :=
  (mem_groundRestrictionKernel _).mpr (fun c => d.map_algebraMap c)

/-- Native larger-ground derivations are the actual kernel of structural precomposition. -/
def restrictGroundEquiv : Derivation k A M ≃ₗ[A]
    groundRestrictionKernel (R := R) (k := k) (A := A) (M := M) where
  toFun d := ⟨restrictGroundLinearMap (R := R) d, restrictGroundLinearMap_mem d⟩
  invFun d := ascendGround d.val ((mem_groundRestrictionKernel d.val).mp d.property)
  left_inv d := by
    apply Derivation.ext
    intro x
    rfl
  right_inv d := by
    apply Subtype.ext
    apply Derivation.ext
    intro x
    rfl
  map_add' _ _ := by
    apply Subtype.ext
    apply Derivation.ext
    intro x
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    apply Derivation.ext
    intro x
    rfl

/-- The kernel equivalence keeps every original derivation value. -/
@[simp]
theorem restrictGroundEquiv_apply (d : Derivation k A M) (x : A) :
    (restrictGroundEquiv (R := R) d).val x = d x := rfl

/-- Its inverse keeps every actual kernel derivation value. -/
@[simp]
theorem restrictGroundEquiv_symm_apply
    (d : groundRestrictionKernel (R := R) (k := k) (A := A) (M := M)) (x : A) :
    (restrictGroundEquiv (R := R)).symm d x = d.val x := rfl

/-- The original ground restriction is injective. -/
theorem restrictGroundLinearMap_injective :
    Function.Injective (restrictGroundLinearMap (R := R) (k := k) (A := A) (M := M)) := by
  intro d e h
  apply Derivation.ext
  intro x
  exact Derivation.congr_fun h x

/-- The exact image of ground restriction is the native precomposition kernel. -/
theorem range_restrictGroundLinearMap :
    LinearMap.range (restrictGroundLinearMap (R := R) (k := k) (A := A) (M := M)) =
      groundRestrictionKernel (R := R) (k := k) (A := A) (M := M) := by
  apply Submodule.ext
  intro d
  constructor
  · rintro ⟨e, rfl⟩
    exact restrictGroundLinearMap_mem e
  · intro hd
    refine ⟨ascendGround d ((mem_groundRestrictionKernel d).mp hd), ?_⟩
    exact restrictGroundLinearMap_ascendGround d _

/-- An original R-derivation ascends precisely when it annihilates the k-image. -/
theorem exists_restrictGround_eq_iff (d : Derivation R A M) :
    (∃ e : Derivation k A M, restrictGroundLinearMap (R := R) e = d) ↔
      ∀ c : k, d (algebraMap k A c) = 0 := by
  change d ∈ LinearMap.range (restrictGroundLinearMap (R := R)) ↔ _
  rw [range_restrictGroundLinearMap, mem_groundRestrictionKernel]

variable {N : Type uN} [AddCommMonoid N] [Module A N] [Module k N] [Module R N]
  [IsScalarTower k A N] [IsScalarTower R k N] [IsScalarTower R A N]

/-- Native coefficient transport commutes with the actual ground restriction. -/
theorem compDer_restrictGroundLinearMap (φ : M →ₗ[A] N) (d : Derivation k A M) :
    restrictGroundLinearMap (R := R) (φ.compDer d) =
      φ.compDer (restrictGroundLinearMap (R := R) d) := by
  apply Derivation.ext
  intro x
  rfl

end Derivation
