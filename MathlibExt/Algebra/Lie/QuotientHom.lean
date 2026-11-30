/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.QuotientUniversal

/-!
# Lie quotient Hom modules as kernels of restriction

Restriction to a Lie submodule is linear on the module of equivariant coefficient maps. Its
native kernel consists of maps vanishing on that submodule. Quotient descent identifies this
kernel with the module of equivariant maps from the actual quotient. Both directions retain
addition, scalar multiplication and represented coefficient values.
-/

@[expose] public section
noncomputable section

universe u v w w'

namespace LieSubmodule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- Restriction to S is linear on the actual module of equivariant coefficient maps. -/
def restrictionMap (S : LieSubmodule R L M) :
    (M →ₗ⁅R,L⁆ N) →ₗ[R] (S →ₗ⁅R,L⁆ N) where
  toFun f := f.comp S.incl
  map_add' f g := by
    apply LieModuleHom.ext
    intro m
    rfl
  map_smul' r f := by
    apply LieModuleHom.ext
    intro m
    rfl

/-- Membership in the native restriction kernel means the original map kills every vector of S. -/
theorem mem_restrictionMap_ker (S : LieSubmodule R L M) (f : M →ₗ⁅R,L⁆ N) :
    f ∈ (restrictionMap (N := N) S).ker ↔ S ≤ f.ker := by
  constructor
  · intro h m hm
    have hr : f.comp S.incl = 0 := (LinearMap.mem_ker).mp h
    change f m = 0
    exact LieModuleHom.congr_fun hr (⟨m, hm⟩ : S)
  · intro h
    apply LinearMap.mem_ker.mpr
    apply LieModuleHom.ext
    intro m
    exact h m.property

/-- Equivariant maps from the quotient form the native kernel of restriction to S. -/
def quotientHomLinearEquiv (S : LieSubmodule R L M) :
    (M ⧸ S →ₗ⁅R,L⁆ N) ≃ₗ[R] (restrictionMap (N := N) S).ker := by
  let descend : (restrictionMap (N := N) S).ker → (M ⧸ S →ₗ⁅R,L⁆ N) := fun f =>
    liftQ S f.val ((mem_restrictionMap_ker S f.val).mp f.property)
  exact
    { toFun := fun f => ⟨f.comp (Quotient.mk' S), by
        apply LinearMap.mem_ker.mpr
        apply LieModuleHom.ext
        intro m
        change f (Quotient.mk' S (m : M)) = 0
        rw [(Quotient.mk_eq_zero S).mpr m.property, map_zero]⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        apply LieModuleHom.ext
        intro m
        rfl
      map_smul' := by
        intro r f
        apply Subtype.ext
        apply LieModuleHom.ext
        intro m
        rfl
      invFun := descend
      left_inv := by
        intro f
        apply quotientHom_ext S
        apply LieModuleHom.ext
        intro m
        rfl
      right_inv := by
        intro f
        apply Subtype.ext
        apply LieModuleHom.ext
        intro m
        rfl }

/-- The linear Hom comparison is actual precomposition by the native quotient projection. -/
theorem quotientHomLinearEquiv_val (S : LieSubmodule R L M) (f : M ⧸ S →ₗ⁅R,L⁆ N) :
    (quotientHomLinearEquiv S f).val = f.comp (Quotient.mk' S) := rfl

/-- Its inverse descends a member of the restriction kernel with its original represented values. -/
theorem quotientHomLinearEquiv_symm_mk (S : LieSubmodule R L M)
    (f : (restrictionMap (N := N) S).ker) (m : M) :
    (quotientHomLinearEquiv S).symm f (Quotient.mk' S m) = f.val m := rfl

end LieSubmodule
