/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Scalar
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Linear coefficient maps on framed extension classes

Coefficient pushout is linear for the canonical S-module structure on
Baer classes. A coefficient map commutes with multiplication by a scalar;
composition of the actual pushout maps gives scalar preservation on classes.

The resulting coefficient functor is additive from small S-modules to
S-modules whose carrier universe contains the full extension-class quotient.
Coefficient linear equivalences induce linear equivalences of these classes.
The construction uses arbitrary modules and retains the original extending
algebra without an S-algebra structure or a flatness hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat

open FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N P : ModuleCat.{u} ↥S}

private theorem coefficientMap_smul_comm (φ : M.carrier →ₗ[↥S] N.carrier) (s : ↥S) :
    φ.comp (s • (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)) =
      (s • (LinearMap.id : N.carrier →ₗ[↥S] N.carrier)).comp φ := by
  ext m
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
    φ.map_smul s m

/-- Actual coefficient pushout commutes with the canonical scalar action on Baer classes. -/
theorem exalcommPushout_smul (φ : M.carrier →ₗ[↥S] N.carrier)
    (s : ↥S) (c : Exalcomm S M) :
    exalcommPushout φ (s • c) = s • exalcommPushout φ c := by
  rw [exalcomm_smul_eq_pushout, exalcomm_smul_eq_pushout,
    exalcommPushout_comp, coefficientMap_smul_comm, ← exalcommPushout_comp]

/-- The existing additive coefficient-pushout map is linear for the canonical module structures. -/
def exalcommPushoutLinearMap (φ : M.carrier →ₗ[↥S] N.carrier) :
    Exalcomm S M →ₗ[↥S] Exalcomm S N where
  toFun := exalcommPushoutHom φ
  map_add' := (exalcommPushoutHom φ).map_add
  map_smul' s c := exalcommPushout_smul φ s c

@[simp]
theorem exalcommPushoutLinearMap_apply (φ : M.carrier →ₗ[↥S] N.carrier) (c : Exalcomm S M) :
    exalcommPushoutLinearMap φ c = exalcommPushout φ c := rfl

@[simp]
theorem exalcommPushoutLinearMap_toAddMonoidHom (φ : M.carrier →ₗ[↥S] N.carrier) :
    (exalcommPushoutLinearMap φ).toAddMonoidHom = exalcommPushoutHom φ := by
  ext c
  rfl

@[simp]
theorem exalcommPushoutLinearMap_id :
    exalcommPushoutLinearMap (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) = LinearMap.id := by
  ext c
  exact exalcommPushout_id c

theorem exalcommPushoutLinearMap_comp (φ : M.carrier →ₗ[↥S] N.carrier)
    (ψ : N.carrier →ₗ[↥S] P.carrier) :
    exalcommPushoutLinearMap (ψ.comp φ) =
      (exalcommPushoutLinearMap ψ).comp (exalcommPushoutLinearMap φ) := by
  ext c
  exact (exalcommPushout_comp φ ψ c).symm

/-- The `S`-modules of Baer extension classes form an additive functor
in the coefficient module. -/
def exalcommModuleFunctor : ModuleCat.{u} ↥S ⥤ ModuleCat.{max v (u + 1)} ↥S where
  obj M := ModuleCat.of ↥S (Exalcomm S M)
  map φ := ModuleCat.ofHom (exalcommPushoutLinearMap φ.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    ext c
    exact exalcommPushout_id c
  map_comp φ ψ := by
    apply ModuleCat.hom_ext
    ext c
    exact (exalcommPushout_comp φ.hom ψ.hom c).symm

@[simp]
theorem exalcommModuleFunctor_map_hom_apply (φ : M ⟶ N) (c : Exalcomm S M) :
    ((exalcommModuleFunctor (S := S)).map φ).hom c = exalcommPushout φ.hom c := rfl

instance exalcommModuleFunctor_additive : (exalcommModuleFunctor (S := S)).Additive where
  map_add {X Y} {φ ψ} := by
    apply ModuleCat.hom_ext
    ext c
    exact exalcommPushout_addCoefficient φ.hom ψ.hom c

/-- Native functoriality carries a coefficient linear equivalence to one on the Baer modules. -/
def exalcommPushoutLinearEquiv (α : M.carrier ≃ₗ[↥S] N.carrier) :
    Exalcomm S M ≃ₗ[↥S] Exalcomm S N :=
  ((exalcommModuleFunctor (S := S)).mapIso α.toModuleIso).toLinearEquiv

@[simp]
theorem exalcommPushoutLinearEquiv_apply (α : M.carrier ≃ₗ[↥S] N.carrier) (c : Exalcomm S M) :
    exalcommPushoutLinearEquiv α c = exalcommPushout α.toLinearMap c := rfl

@[simp]
theorem exalcommPushoutLinearEquiv_symm_apply (α : M.carrier ≃ₗ[↥S] N.carrier)
    (c : Exalcomm S N) :
    (exalcommPushoutLinearEquiv α).symm c = exalcommPushout α.symm.toLinearMap c := rfl

theorem exalcommPushoutLinearEquiv_toLinearMap (α : M.carrier ≃ₗ[↥S] N.carrier) :
    (exalcommPushoutLinearEquiv α).toLinearMap = exalcommPushoutLinearMap α.toLinearMap := by
  ext c
  rfl

/-- On a representative, a coefficient linear equivalence is the already constructed reframe. -/
theorem exalcommPushoutLinearEquiv_mk (α : M.carrier ≃ₗ[↥S] N.carrier)
    (e : FramedSquareZeroExtension S M) :
    exalcommPushoutLinearEquiv α (_root_.Quotient.mk' e) = _root_.Quotient.mk' (e.reframe α) := by
  rw [exalcommPushoutLinearEquiv_apply, exalcommPushout_mk]
  exact _root_.Quotient.sound (pushoutReframeHom e α).equiv

end CommAlgCat
