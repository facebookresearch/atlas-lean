/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPositiveSemilinear

/-!
# Native restriction coherence for positive shuffle coefficient maps

The algebra-linear coefficient map has the original ground-linear positive map
as its restriction. The comparison is the native restriction-of-scalars composition
isomorphism, specialized using the ground-algebra equation of the specified algebra map.
Identity and composition retain that native comparison, rather than identifying different
module actions by a definitional equality.

The raw and quotient laws are proved on the same original tensors. Their projections
and the existing positive shuffle maps are unchanged. No flatness, injectivity or
isomorphism of a coefficient map is assumed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

universe u v₁ v₂ v₃ w z

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {B : Type v₂} [CommRing B] [Algebra k B]
  {C : Type v₃} [CommRing C] [Algebra k C]

/-- Native ground restriction, using the actual algebra-map commutation equation. -/
def algebraGroundRestrictionNatIso (g : A →ₐ[k] B) :
    (ModuleCat.restrictScalars.{w} g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        (ModuleCat.restrictScalars.{w} (algebraMap k A)).mapHomologicalComplex
          (ComplexShape.down ℕ) ≅
      (ModuleCat.restrictScalars.{w} (algebraMap k B)).mapHomologicalComplex
        (ComplexShape.down ℕ) :=
  Functor.mapHomologicalComplexCompIso
    (ModuleCat.restrictScalarsComp' (algebraMap k A) g.toRingHom (algebraMap k B)
      (by ext r; exact (g.commutes r).symm)).symm (ComplexShape.down ℕ)

@[simp]
theorem algebraGroundRestrictionNatIso_hom_app_f_apply (g : A →ₐ[k] B)
    (K : ChainComplex (ModuleCat.{w} B) ℕ) (n : ℕ) (x : K.X n) :
    (((algebraGroundRestrictionNatIso g).hom.app K).f n).hom x = x := rfl

@[simp]
theorem algebraGroundRestrictionNatIso_inv_app_f_apply (g : A →ₐ[k] B)
    (K : ChainComplex (ModuleCat.{w} B) ℕ) (n : ℕ) (x : K.X n) :
    (((algebraGroundRestrictionNatIso g).inv.app K).f n).hom x = x := rfl

/-- Ground restriction commutes with every original map of `B`-module complexes. -/
@[reassoc]
theorem algebraGroundRestrictionNatIso_naturality (g : A →ₐ[k] B)
    {K L : ChainComplex (ModuleCat.{w} B) ℕ} (f : K ⟶ L) :
    ((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex
        (ComplexShape.down ℕ)).map
        (((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)).map f) ≫
        (algebraGroundRestrictionNatIso g).hom.app L =
      (algebraGroundRestrictionNatIso g).hom.app K ≫
        ((ModuleCat.restrictScalars (algebraMap k B)).mapHomologicalComplex
          (ComplexShape.down ℕ)).map f :=
  (algebraGroundRestrictionNatIso g).hom.naturality f

/-- Native restriction by the identity, prolonged to the original complex category. -/
def algebraRestrictionIdNatIso (A : Type v₁) [CommRing A] :
    (ModuleCat.restrictScalars.{w} (RingHom.id A)).mapHomologicalComplex
        (ComplexShape.down ℕ) ≅
      𝟭 (ChainComplex (ModuleCat.{w} A) ℕ) :=
  NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsId A) (ComplexShape.down ℕ) ≪≫
    Functor.mapHomologicalComplexIdIso (ModuleCat.{w} A) (ComplexShape.down ℕ)

@[simp]
theorem algebraRestrictionIdNatIso_hom_app_f_apply
    (K : ChainComplex (ModuleCat.{w} A) ℕ) (n : ℕ) (x : K.X n) :
    (((algebraRestrictionIdNatIso A).hom.app K).f n).hom x = x := rfl

@[simp]
theorem algebraRestrictionIdNatIso_inv_app_f_apply
    (K : ChainComplex (ModuleCat.{w} A) ℕ) (n : ℕ) (x : K.X n) :
    (((algebraRestrictionIdNatIso A).inv.app K).f n).hom x = x := rfl

/-- Native single-to-double restriction for two specified algebra maps. -/
def algebraRestrictionCompNatIso (g : A →ₐ[k] B) (h : B →ₐ[k] C) :
    (ModuleCat.restrictScalars.{w} (h.comp g).toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ) ≅
      (ModuleCat.restrictScalars.{w} h.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ) ⋙
        (ModuleCat.restrictScalars.{w} g.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ) :=
  (Functor.mapHomologicalComplexCompIso
    (ModuleCat.restrictScalarsComp' g.toRingHom h.toRingHom (h.comp g).toRingHom rfl).symm
    (ComplexShape.down ℕ)).symm

@[simp]
theorem algebraRestrictionCompNatIso_hom_app_f_apply (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (K : ChainComplex (ModuleCat.{w} C) ℕ) (n : ℕ) (x : K.X n) :
    (((algebraRestrictionCompNatIso g h).hom.app K).f n).hom x = x := rfl

@[simp]
theorem algebraRestrictionCompNatIso_inv_app_f_apply (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (K : ChainComplex (ModuleCat.{w} C) ℕ) (n : ℕ) (x : K.X n) :
    (((algebraRestrictionCompNatIso g h).inv.app K).f n).hom x = x := rfl

variable {M N P : Type (max u v₁ v₂ v₃ z)}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P]
  [Module A M] [Module B N] [Module C P]
  [SMulCommClass k A M] [SMulCommClass k B N] [SMulCommClass k C P]
  [IsScalarTower k A M] [IsScalarTower k B N] [IsScalarTower k C P]

local instance restrictionCoefficientTensorStructure :
    MonoidalCategoryStruct (ModuleCat.{max u v₁ v₂ v₃ z} k) :=
  ModuleCat.UniverseTensor.tensorStructure.{u, max v₁ v₂ v₃ z} (R := k)

local instance restrictionCoefficientMonoidalCategory :
    MonoidalCategory (ModuleCat.{max u v₁ v₂ v₃ z} k) :=
  ModuleCat.UniverseTensor.monoidalCategory.{u, max v₁ v₂ v₃ z} (R := k)

local instance restrictionCoefficientMonoidalPreadditive :
    MonoidalPreadditive (ModuleCat.{max u v₁ v₂ v₃ z} k) :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{u, max v₁ v₂ v₃ z} (R := k)

local instance restrictionCoefficientMonoidalLinear :
    MonoidalLinear k (ModuleCat.{max u v₁ v₂ v₃ z} k) :=
  ModuleCat.UniverseTensor.monoidalLinear.{u, max v₁ v₂ v₃ z} (R := k)

/-- Component form of the existing ground-linear positive projection equation. -/
theorem positiveQuotientMap_f_mk (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    ((positiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf).f n).hom
        ((rawPositiveRelations k A M n).mkQ x) =
      (rawPositiveRelations k B N n).mkQ
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun t => t.f n)
      (positiveQuotientMap_projection.{u, v₁, v₂, max v₃ z} g f hf)) x
  change ((positiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf).f n).hom
      ((rawPositiveRelations k A M n).mkQ x) =
    (rawPositiveRelations k B N n).mkQ
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) at h
  exact h

/-- Restriction of the new algebra-linear map is the same original ground coefficient map. -/
@[reassoc]
theorem algebraPositiveQuotientMap_ground_naturality (g : A →ₐ[k] B)
    (f : M →ₗ[k] N) (hf : ∀ a m, f (a • m) = g a • f m) :
    (algebraPositiveQuotientRestrictionIso k A M).hom ≫
        positiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf =
      ((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
          (algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf) ≫
        (algebraGroundRestrictionNatIso g).hom.app (algebraPositiveQuotientComplex k B N) ≫
        (algebraPositiveQuotientRestrictionIso k B N).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  refine Quotient.inductionOn' q ?_
  intro x
  change ((positiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf).f n).hom
      ((algebraPositiveQuotientRestrictionLevelIso k A M n).hom.hom
        ((algebraPositiveRelations k A M n).mkQ x)) =
    (algebraPositiveQuotientRestrictionLevelIso k B N n).hom.hom
      (((algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf).f n).hom
        ((algebraPositiveRelations k A M n).mkQ x))
  simpa only [algebraPositiveQuotientRestrictionLevelIso_mk,
    algebraPositiveQuotientMap_f_mk] using positiveQuotientMap_f_mk g f hf n x

/-- The identity raw coefficient map retains the inverse native identity-restriction chart. -/
theorem algebraRawCoefficientMap_id :
    algebraRawCoefficientMap.{u, v₁, v₁, max v₂ v₃ z} (AlgHom.id k A)
        (LinearMap.id : M →ₗ[k] M) (fun _ _ => rfl) =
      (algebraRestrictionIdNatIso A).inv.app (algebraRawComplex k A M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
      (LinearMap.id : M →ₗ[k] M) n x = x
  simp only [ModuleCat.Algebra.Hochschild.linearMap_id, LinearMap.id_apply]

/-- The identity quotient map is characterized on the original quotient representatives. -/
theorem algebraPositiveQuotientMap_id :
    algebraPositiveQuotientMap.{u, v₁, v₁, max v₂ v₃ z} (AlgHom.id k A)
        (LinearMap.id : M →ₗ[k] M) (fun _ _ => rfl) =
      (algebraRestrictionIdNatIso A).inv.app (algebraPositiveQuotientComplex k A M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  refine Quotient.inductionOn' q ?_
  intro x
  change (algebraPositiveRelations k A M n).mkQ
      (ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
        (LinearMap.id : M →ₗ[k] M) n x) = (algebraPositiveRelations k A M n).mkQ x
  simp only [ModuleCat.Algebra.Hochschild.linearMap_id, LinearMap.id_apply]

/-- Raw coefficient composition uses the inverse native restriction-composition chart. -/
theorem algebraRawCoefficientMap_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (hf' : ∀ b n, f' (b • n) = h b • f' n) :
    algebraRawCoefficientMap.{u, v₁, v₂, max v₃ z} g f hf ≫
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
          (algebraRawCoefficientMap.{u, v₂, v₃, max v₁ z} h f' hf') ≫
        (algebraRestrictionCompNatIso g h).inv.app (algebraRawComplex k C P) =
      algebraRawCoefficientMap.{u, v₁, v₃, max v₂ z} (h.comp g) (f'.comp f)
        (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ModuleCat.Algebra.Hochschild.linearMap h.toNonUnitalAlgHom f' n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) =
    ModuleCat.Algebra.Hochschild.linearMap (h.toNonUnitalAlgHom.comp g.toNonUnitalAlgHom)
      (f'.comp f) n x
  exact LinearMap.congr_fun
    (ModuleCat.Algebra.Hochschild.linearMap_comp g.toNonUnitalAlgHom h.toNonUnitalAlgHom
      f f' n) x

/-- Quotient coefficient composition retains every original tensor and native restriction. -/
theorem algebraPositiveQuotientMap_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (hf' : ∀ b n, f' (b • n) = h b • f' n) :
    algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf ≫
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
          (algebraPositiveQuotientMap.{u, v₂, v₃, max v₁ z} h f' hf') ≫
        (algebraRestrictionCompNatIso g h).inv.app (algebraPositiveQuotientComplex k C P) =
      algebraPositiveQuotientMap.{u, v₁, v₃, max v₂ z} (h.comp g) (f'.comp f)
        (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  refine Quotient.inductionOn' q ?_
  intro x
  change (algebraPositiveRelations k C P n).mkQ
      (ModuleCat.Algebra.Hochschild.linearMap h.toNonUnitalAlgHom f' n
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x)) =
    (algebraPositiveRelations k C P n).mkQ
      (ModuleCat.Algebra.Hochschild.linearMap
        (h.toNonUnitalAlgHom.comp g.toNonUnitalAlgHom) (f'.comp f) n x)
  exact congrArg (algebraPositiveRelations k C P n).mkQ
    (LinearMap.congr_fun
      (ModuleCat.Algebra.Hochschild.linearMap_comp g.toNonUnitalAlgHom h.toNonUnitalAlgHom
        f f' n) x)

end ModuleCat.Algebra.Hochschild.Symmetric
