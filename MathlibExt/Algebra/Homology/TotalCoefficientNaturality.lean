/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexMap

/-!
# Coefficient naturality of the canonical finite-fiber total comparison

The existing total comparison commutes with an arbitrary natural transformation
of additive coefficient functors. The proof uses the original summand inclusions
and the transformation's actual naturality square. Only the three specified
totals and the finite total fibers are needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w₁ w₂ w

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  {I₁ : Type w₁} {I₂ : Type w₂} {I : Type w}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape I)
  [TotalComplexShape c₁ c₂ c] [DecidableEq I] [FiniteTotalFibers c₁ c₂ c]
  (K : HomologicalComplex₂ C c₁ c₂)
  [K.HasTotal c] [(mapBicomplex F K).HasTotal c] [(mapBicomplex G K).HasTotal c]

/-- The canonical finite-fiber total comparison commutes with any actual
coefficient natural transformation, including noninvertible transformations. -/
@[reassoc]
theorem mapTotalIsoOfHasTotal_coefficient_naturality (α : F ⟶ G) :
    (α.mapHomologicalComplex c).app (K.total c) ≫ (mapTotalIsoOfHasTotal G c K).hom =
      (mapTotalIsoOfHasTotal F c K).hom ≫
        total.map (((α.mapHomologicalComplex c₂).mapHomologicalComplex c₁).app K) c := by
  apply (cancel_epi (mapTotalIsoOfHasTotal F c K).inv).1
  simp only [Iso.inv_hom_id_assoc]
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Category.assoc]
  apply HomologicalComplex₂.total.hom_ext
  intro i₁ i₂ h
  rw [ιTotal_map]
  change (mapBicomplex F K).ιTotal c i₁ i₂ n h ≫
      (mapTotalXIsoOfHasTotal F c K n).inv ≫ α.app ((K.total c).X n) ≫
        (mapTotalXIsoOfHasTotal G c K n).hom =
    α.app ((K.X i₁).X i₂) ≫ (mapBicomplex G K).ιTotal c i₁ i₂ n h
  rw [← Category.assoc, mapped_ιTotal_comp_mapTotalXIsoOfHasTotal_inv F c K,
    ← Category.assoc, α.naturality, Category.assoc,
    map_ιTotal_comp_mapTotalXIsoOfHasTotal_hom G c K]

end HomologicalComplex₂
