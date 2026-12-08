/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.Adjunction
public import MathlibExt.CategoryTheory.Abelian.Projective.MapAt
public import MathlibExt.Algebra.Homology.Embedding.MapExtend
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Ext adjunction through one mapped projective resolution

Suppose an additive adjunction sends a specified projective resolution to
a projective resolution: its mapped terms are projective and its mapped
augmentation is a quasi-isomorphism. The projective Ext readers and the
homogeneous cohomology adjunction then compute Ext across that adjunction.
Neither functor is assumed to preserve homology globally.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

universe u₁ u₂ v₁ v₂ w₁ w₂

namespace CategoryTheory.Adjunction

private theorem homClass_comp {C : Type*} [Category* C] [Preadditive C]
    {K L M : CochainComplex C ℤ} (f : K ⟶ L) (g : L ⟶ M) :
    (CohomologyClass.mk (Cocycle.ofHom f)).comp
        (CohomologyClass.mk (Cocycle.ofHom g)) (zero_add 0) =
      CohomologyClass.mk (Cocycle.ofHom (f ≫ g)) := by
  rw [CohomologyClass.comp_mk]
  apply congrArg CohomologyClass.mk
  apply Subtype.ext
  exact (Cochain.ofHom_comp f g).symm

private def precompIso {C : Type*} [Category* C] [Preadditive C]
    {K K' L : CochainComplex C ℤ} (e : K' ≅ K) (n : ℤ) :
    CohomologyClass K L n ≃+ CohomologyClass K' L n where
  toFun a := (CohomologyClass.mk (Cocycle.ofHom e.hom)).comp a (zero_add n)
  invFun a := (CohomologyClass.mk (Cocycle.ofHom e.inv)).comp a (zero_add n)
  left_inv a := by
    rw [← CohomologyClass.comp_assoc (CohomologyClass.mk (Cocycle.ofHom e.inv))
      (CohomologyClass.mk (Cocycle.ofHom e.hom)) a (zero_add 0) (zero_add n) (by omega)]
    rw [homClass_comp, e.inv_hom_id, CohomologyClass.mk_id_comp]
  right_inv a := by
    rw [← CohomologyClass.comp_assoc (CohomologyClass.mk (Cocycle.ofHom e.hom))
      (CohomologyClass.mk (Cocycle.ofHom e.inv)) a (zero_add 0) (zero_add n) (by omega)]
    rw [homClass_comp, e.hom_inv_id, CohomologyClass.mk_id_comp]
  map_add' a b := CohomologyClass.comp_add _ a b (zero_add n)

private def postcompIso {C : Type*} [Category* C] [Preadditive C]
    {K L L' : CochainComplex C ℤ} (e : L ≅ L') (n : ℤ) :
    CohomologyClass K L n ≃+ CohomologyClass K L' n where
  toFun a := a.comp (CohomologyClass.mk (Cocycle.ofHom e.hom)) (add_zero n)
  invFun a := a.comp (CohomologyClass.mk (Cocycle.ofHom e.inv)) (add_zero n)
  left_inv a := by
    rw [CohomologyClass.comp_assoc a (CohomologyClass.mk (Cocycle.ofHom e.hom))
      (CohomologyClass.mk (Cocycle.ofHom e.inv)) (add_zero n) (zero_add 0) (by omega)]
    rw [homClass_comp, e.hom_inv_id, CohomologyClass.comp_mk_id]
  right_inv a := by
    rw [CohomologyClass.comp_assoc a (CohomologyClass.mk (Cocycle.ofHom e.inv))
      (CohomologyClass.mk (Cocycle.ofHom e.hom)) (add_zero n) (zero_add 0) (by omega)]
    rw [homClass_comp, e.inv_hom_id, CohomologyClass.comp_mk_id]
  map_add' a b := CohomologyClass.add_comp a b _ (add_zero n)

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasExt.{w₁} C] [HasExt.{w₂} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  (adj : F ⊣ G) {X : C}

/-- The cochain extension of the mapped resolution is compared by the zero-extension owner. -/
def mappedProjectiveCochainIso (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X)) :
    (F.mapProjectiveResolutionAt P hprojective haugmentation).cochainComplex ≅
      (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex :=
  (F.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).app P.complex

/-- The adjunction computes Ext at a source whose specified resolution maps to a resolution. -/
def extEquivAtProjectiveResolution (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X))
    (Y : D) (n : ℕ) : Ext.{w₂} (F.obj X) Y n ≃+ Ext.{w₁} X (G.obj Y) n :=
  ((F.mapProjectiveResolutionAt P hprojective haugmentation).extAddEquivCohomologyClass
    (Y := Y) (n := n)).trans
    ((precompIso (mappedProjectiveCochainIso (F := F) P hprojective haugmentation).symm (n : ℤ)).trans
    ((CohomologyClass.adjointEquiv adj (n : ℤ)).trans
    ((postcompIso ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).app Y)
      (n : ℤ)).trans (P.extAddEquivCohomologyClass (Y := G.obj Y) (n := n)).symm)))

end CategoryTheory.Adjunction
