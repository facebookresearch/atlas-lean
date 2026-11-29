/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModuleAsphericityHornCorrection
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Boundary lifting from normalized module asphericity

Let P be an augmented simplicial module over a ring R. If its canonical
normalized augmentation is a quasi-isomorphism, the underlying augmentation
has the right lifting property against every boundary inclusion, including
dimension zero. Degree-zero surjectivity provides the vertex lift; positive
dimensions use horn correction by normalized obstruction fillers.

The ring and module-carrier universes are independent. The statement uses
the actual boundary family and lifting squares, without a full model structure.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace AlgebraicTopology.ModuleResolutionAsphericity

variable {R : Type u} [Ring R]
  (P : SimplicialObject.Augmented (ModuleCat.{v} R))


local notation "normalized" P => AlgebraicTopology.NormalizedAugmentation.complex P
local notation "augmentation" P => AlgebraicTopology.NormalizedAugmentation.augmentation P
local notation "underlying" P =>
  ((SimplicialObject.Augmented.whiskering (ModuleCat.{v} R) (Type v)).obj
    (forget (ModuleCat.{v} R))).obj P

section Aspherical

variable [QuasiIso (augmentation P)]

/--
If the normalized module augmentation is a quasi-isomorphism, its underlying
simplicial-set augmentation has the right lifting property against the boundary
inclusion in every dimension `n`, including zero.
-/
theorem hasLiftingProperty_boundary_of_quasiIso (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{v} n).ι (underlying P).hom := by
  constructor
  intro top bottom sq
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := original_augmentation_zero_surjective_of_quasiIso P
      (SSet.yonedaEquiv bottom)
    let ψ : (SSet.stdSimplex.obj ⦋0⦌) ⟶ (underlying P).left := SSet.yonedaEquiv.symm x
    have hp : ψ ≫ (underlying P).hom = bottom := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      change (P.hom.app (op ⦋0⦌)).hom (SSet.yonedaEquiv ψ) = SSet.yonedaEquiv bottom
      have hψ : SSet.yonedaEquiv ψ = x :=
        (SSet.yonedaEquiv (X := (underlying P).left) (n := ⦋0⦌)).apply_symm_apply _
      exact (congrArg (P.hom.app (op ⦋0⦌)).hom hψ).trans hx
    exact CommSq.HasLift.mk' ⟨ψ, SSet.boundary.hom_ext₀, hp⟩
  | succ n =>
    obtain ⟨ψ, hleft, hright⟩ := exists_original_boundary_lift_of_quasiIso P n top bottom sq
    exact CommSq.HasLift.mk' ⟨ψ, hleft, hright⟩

/--
The underlying augmentation of an additively aspherical simplicial module has the
right lifting property against the Kan–Quillen generating boundary inclusions.
-/
theorem underlying_mem_I_rlp_of_quasiIso :
    SSet.modelCategoryQuillen.I.{v}.rlp (underlying P).hom := by
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_boundary_of_quasiIso P n

end Aspherical

end AlgebraicTopology.ModuleResolutionAsphericity

end
