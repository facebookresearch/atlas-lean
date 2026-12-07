/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Grothendieck.ColumnCollapse
public import MathlibExt.Algebra.Homology.CartanEilenberg.Comparison

/-!
# Naturality of mapped Cartan–Eilenberg augmentations

The mapped resolution augmentation preserves its endpoint comparison.
The resulting column squares assemble into a square of bicomplexes.
Native totalization symmetry and the singleton total comparison preserve
that square, giving naturality of the same mapped total augmentation used
in the acyclic-column collapse.
-/

@[expose] public noncomputable section

universe uD uE vD vE

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

namespace CategoryTheory.ProjectiveResolution

variable {D : Type uD} {E : Type uE}
  [Category.{vD} D] [Category.{vE} E] [Abelian D] [Abelian E]
  [HasProjectiveResolutions D] (U : D ⥤ E) [U.Additive]
  {X Y : D} {P : ProjectiveResolution X} {Q : ProjectiveResolution Y} {g : X ⟶ Y}

/-- Mapping the resolution augmentation retains the prescribed endpoint map. -/
@[reassoc]
lemma mappedResolutionAugmentation_naturality (φ : Hom P Q g) :
    (U.mapHomologicalComplex (.down ℕ)).map φ.hom ≫ mappedResolutionAugmentation U Q =
      mappedResolutionAugmentation U P ≫ (ChainComplex.single₀ E).map (U.map g) := by
  simp only [mappedResolutionAugmentation, Category.assoc]
  rw [← Category.assoc, ← Functor.map_comp, φ.hom_comp_π, Functor.map_comp, Category.assoc]
  rw [(HomologicalComplex.singleMapHomologicalComplex U (.down ℕ) 0).hom.naturality]
  simp only [Category.assoc]

end CategoryTheory.ProjectiveResolution

namespace HomologicalComplex₂

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {B B' : HomologicalComplex₂ E (.down ℕ) (.down ℕ)}

/-- The inverse native totalization symmetry preserves a bicomplex map. -/
@[reassoc]
lemma totalFlipIso_inv_naturality (φ : B ⟶ B') :
    total.map φ (.down ℕ) ≫ (B'.totalFlipIso (.down ℕ)).inv =
      (B.totalFlipIso (.down ℕ)).inv ≫
        total.map ((flipFunctor E (.down ℕ) (.down ℕ)).map φ) (.down ℕ) := by
  ext n
  apply total.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f, Category.assoc, ιTotal_map_assoc,
    ιTotal_totalFlipIso_f_inv, Linear.units_smul_comp, ιTotal_map,
    Linear.comp_units_smul]

end HomologicalComplex₂

namespace HomologicalComplex.CartanEilenbergResolution

variable {D : Type uD} {E : Type uE}
  [Category.{vD} D] [Category.{vE} E] [Abelian D] [Abelian E]
  [HasProjectiveResolutions D]
  {L L' : ChainComplex D ℕ} {P : CartanEilenbergResolution L}
  {Q : CartanEilenbergResolution L'} {g : L ⟶ L'}
  (U : D ⥤ E) [U.Additive]

/-- The mapped strict column comparison preserves the flipped augmentation. -/
@[reassoc]
lemma Hom.mappedFlippedAugmentation_naturality (φ : Hom P Q g) :
    (HomologicalComplex₂.flipFunctor E (.down ℕ) (.down ℕ)).map
        (((U.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).map
          φ.bicomplexHom) ≫ mappedFlippedAugmentation Q U =
      mappedFlippedAugmentation P U ≫
        singleMapBicomplexFunctorDownNat.map ((U.mapHomologicalComplex (.down ℕ)).map g) := by
  ext j
  rw [mappedFlippedAugmentation_f, mappedFlippedAugmentation_f]
  exact ProjectiveResolution.mappedResolutionAugmentation_naturality U
    (φ.termHom j).toProjectiveResolutionHom

/-- The native totalization of the mapped strict comparison retains the original augmentation. -/
@[reassoc]
lemma Hom.mappedTotalAugmentation_naturality (φ : Hom P Q g) :
    total.map (((U.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).map
        φ.bicomplexHom) (.down ℕ) ≫ mappedTotalAugmentation Q U =
      mappedTotalAugmentation P U ≫ (U.mapHomologicalComplex (.down ℕ)).map g := by
  let m := ((U.mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).map
    φ.bicomplexHom
  have h := totalAugmentationDownNat_naturality
    ((flipFunctor E (.down ℕ) (.down ℕ)).map m)
    ((U.mapHomologicalComplex (.down ℕ)).map g)
    (mappedFlippedAugmentation P U) (mappedFlippedAugmentation Q U)
    (φ.mappedFlippedAugmentation_naturality U)
  simp only [mappedTotalAugmentation, Category.assoc]
  rw [← Category.assoc, totalFlipIso_inv_naturality, Category.assoc, h]
  simp only [Category.assoc]

end HomologicalComplex.CartanEilenbergResolution
