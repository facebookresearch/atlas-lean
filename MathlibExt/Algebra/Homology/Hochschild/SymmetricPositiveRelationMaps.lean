/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPositiveHomology
public import MathlibExt.Algebra.Homology.Hochschild.PositiveAlgebraCochainKernel
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Coefficient maps on the original positive shuffle relation sequence

The actual semilinear tensor map preserves the original relation submodules.
Its restriction to those submodules commutes with the original boundary and inclusion.
Together with the already constructed raw and quotient maps it gives a map of the
original relation–raw–quotient short complexes into the native restricted target.

Every vertical map uses the same original coefficient map. The inclusion and projection
squares are proved from their actual components; no commuting-square premise is added.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v₁ v₂ v₃ z

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {B : Type v₂} [CommRing B] [Algebra k B]
  {C : Type v₃} [CommRing C] [Algebra k C]
  {M N P : Type (max u v₁ v₂ v₃ z)}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P]
  [Module A M] [Module B N] [Module C P]
  [SMulCommClass k A M] [SMulCommClass k B N] [SMulCommClass k C P]
  [IsScalarTower k A M] [IsScalarTower k B N] [IsScalarTower k C P]

/-- The original tensor map restricted to the actual relation submodules. -/
def algebraPositiveRelationMapComponent (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (algebraPositiveRelationComplex k A M).X n ⟶
      (ModuleCat.restrictScalars g.toRingHom).obj
        ((algebraPositiveRelationComplex k B N).X n) :=
  ModuleCat.ofHom
    { toFun := fun x =>
        ⟨algebraCoefficientTensorMap g f hf n x.val,
          algebraCoefficientTensorMap_relations g f hf n x.property⟩
      map_add' := fun x y => by
        apply Subtype.ext
        exact (algebraCoefficientTensorMap g f hf n).map_add x.val y.val
      map_smul' := fun a x => by
        apply Subtype.ext
        change algebraCoefficientTensorMap g f hf n (a • x.val) =
          g a • algebraCoefficientTensorMap g f hf n x.val
        exact (algebraCoefficientTensorMap g f hf n).map_smulₛₗ a x.val }

@[simp]
theorem algebraPositiveRelationMapComponent_val (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : (algebraPositiveRelationComplex k A M).X n) :
    ((algebraPositiveRelationMapComponent g f hf n).hom x).val =
      ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x.val := rfl

/-- The restricted map commutes with the original relation differential. -/
theorem algebraPositiveRelationMapComponent_comm (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    algebraPositiveRelationMapComponent g f hf (n + 1) ≫
        (ModuleCat.restrictScalars g.toRingHom).map
          (algebraPositiveRelationDifferential k B N n) =
      algebraPositiveRelationDifferential k A M n ≫
        algebraPositiveRelationMapComponent g f hf n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have h := ConcreteCategory.congr_hom
    ((coefficientChainMap.{u, v₁, v₂, max v₃ z} g f hf).comm (n + 1) n) x.val
  change algebraBoundary k B N n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f (n + 1) x.val) =
    ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
      (algebraBoundary k A M n x.val) at h ⊢
  exact h

/-- The actual semilinear coefficient map on the relation subcomplex. -/
def algebraPositiveRelationMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    algebraPositiveRelationComplex k A M ⟶
      ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (algebraPositiveRelationComplex k B N) :=
  ChainComplex.ofHom (fun n => algebraPositiveRelationMapComponent g f hf n) (by
    intro n
    simpa only [algebraPositiveRelationComplex, Functor.mapHomologicalComplex_obj_d,
      ChainComplex.of_d] using algebraPositiveRelationMapComponent_comm g f hf n)

@[simp]
theorem algebraPositiveRelationMap_f_val (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : (algebraPositiveRelationComplex k A M).X n) :
    (((algebraPositiveRelationMap g f hf).f n).hom x).val =
      ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x.val := rfl

/-- The original relation inclusion retains the same underlying coefficient tensor map. -/
@[reassoc]
theorem algebraPositiveRelationMap_inclusion (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    algebraPositiveRelationMap g f hf ≫
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)).map (algebraPositiveRelationInclusion k B N) =
      algebraPositiveRelationInclusion k A M ≫
        algebraRawCoefficientMap.{u, v₁, v₂, max v₃ z} g f hf := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Identity on the relation complex, with the native identity-restriction target. -/
theorem algebraPositiveRelationMap_id :
    algebraPositiveRelationMap (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M)
        (fun _ _ => rfl) =
      (algebraRestrictionIdNatIso A).inv.app (algebraPositiveRelationComplex k A M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ModuleCat.Algebra.Hochschild.linearMap (NonUnitalAlgHom.id k A)
    (LinearMap.id : M →ₗ[k] M) n x.val = x.val
  simp only [ModuleCat.Algebra.Hochschild.linearMap_id, LinearMap.id_apply]

/-- Composition retains the original relation elements and native restriction chart. -/
theorem algebraPositiveRelationMap_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (hf' : ∀ b n, f' (b • n) = h b • f' n) :
    algebraPositiveRelationMap g f hf ≫
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)).map (algebraPositiveRelationMap h f' hf') ≫
        (algebraRestrictionCompNatIso g h).inv.app (algebraPositiveRelationComplex k C P) =
      algebraPositiveRelationMap (h.comp g) (f'.comp f)
        (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ModuleCat.Algebra.Hochschild.linearMap h.toNonUnitalAlgHom f' n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x.val) =
    ModuleCat.Algebra.Hochschild.linearMap
      (h.toNonUnitalAlgHom.comp g.toNonUnitalAlgHom) (f'.comp f) n x.val
  exact LinearMap.congr_fun
    (ModuleCat.Algebra.Hochschild.linearMap_comp g.toNonUnitalAlgHom h.toNonUnitalAlgHom
      f f' n) x.val

/-- The original algebra-linear relation, raw and positive-quotient short complex. -/
def algebraPositiveShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{max u v₁ v₂ v₃ z} A) ℕ) :=
  ShortComplex.mk (algebraPositiveRelationInclusion k A M)
    (algebraRawPositiveProjection k A M) (algebraPositiveRelationInclusion_projection k A M)

/-- The original relation inclusion is mono because each component is a subtype inclusion. -/
theorem algebraPositiveRelationInclusion_mono :
    Mono (algebraPositiveRelationInclusion k A M) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono (ModuleCat.ofHom (algebraPositiveRelations k A M n).subtype)
  apply (ModuleCat.mono_iff_injective _).2
  exact Subtype.val_injective

/-- The original relation sequence is short exact, using its already earned cokernel. -/
theorem algebraPositiveShortComplex_shortExact :
    (algebraPositiveShortComplex (k := k) (A := A) (M := M)).ShortExact := by
  let S := algebraPositiveShortComplex (k := k) (A := A) (M := M)
  have h : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    algebraPositiveQuotientCoforkIsColimit k A M
  exact
    { exact := S.exact_of_g_is_cokernel h
      mono_f := algebraPositiveRelationInclusion_mono (k := k) (A := A) (M := M)
      epi_g := epi_of_isColimit_cofork h }

/-- Native exact restriction preserves this original short exact sequence. -/
theorem algebraPositiveShortComplex_restrict_shortExact (g : A →ₐ[k] B) :
    ((algebraPositiveShortComplex (k := k) (A := B) (M := N)).map
      ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
        (ComplexShape.down ℕ))).ShortExact :=
  (algebraPositiveShortComplex_shortExact (k := k) (A := B) (M := N)).map_of_exact
    ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ))

/-- All three actual vertical maps form the same original short-complex map. -/
def algebraPositiveShortComplexMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    algebraPositiveShortComplex (k := k) (A := A) (M := M) ⟶
      (algebraPositiveShortComplex (k := k) (A := B) (M := N)).map
        ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
          (ComplexShape.down ℕ)) where
  τ₁ := algebraPositiveRelationMap g f hf
  τ₂ := algebraRawCoefficientMap.{u, v₁, v₂, max v₃ z} g f hf
  τ₃ := algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf
  comm₁₂ := algebraPositiveRelationMap_inclusion g f hf
  comm₂₃ := (algebraPositiveQuotientMap_projection g f hf).symm

@[simp]
theorem algebraPositiveShortComplexMap_τ₁ (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    (algebraPositiveShortComplexMap g f hf).τ₁ = algebraPositiveRelationMap g f hf := rfl

@[simp]
theorem algebraPositiveShortComplexMap_τ₂ (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    (algebraPositiveShortComplexMap g f hf).τ₂ =
      algebraRawCoefficientMap.{u, v₁, v₂, max v₃ z} g f hf := rfl

@[simp]
theorem algebraPositiveShortComplexMap_τ₃ (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    (algebraPositiveShortComplexMap g f hf).τ₃ =
      algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf := rfl

end ModuleCat.Algebra.Hochschild.Symmetric
