/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Abelian.Projective.ShortExactMiddle
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Functor transport of a supplied middle resolution

An additive functor preserving projective objects and homology maps a supplied short exact
row of complexes and its augmentation to the corresponding row in the target category.
The mapped projective resolution agrees with the resolution constructed from this row.
The comparison preserves the augmentation and its homology maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive] [H.PreservesProjectiveObjects] [H.PreservesHomology]

local instance transport_preservesFiniteLimits : PreservesFiniteLimits H :=
  Functor.preservesFiniteLimits_of_preservesHomology H

local instance transport_preservesFiniteColimits : PreservesFiniteColimits H :=
  Functor.preservesFiniteColimits_of_preservesHomology H

/-- Native single-complex comparisons transport the original single augmentation row. -/
def singleRowTransportIso (A : ShortComplex C) :
    ((A.map (ChainComplex.single₀ C)).map (H.mapHomologicalComplex (ComplexShape.down ℕ))) ≅
      (A.map H).map (ChainComplex.single₀ D) :=
  let e := HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.down ℕ) 0
  ShortComplex.isoMk (e.app A.X₁) (e.app A.X₂) (e.app A.X₃)
    (e.hom.naturality A.f).symm (e.hom.naturality A.g).symm

section Supplied

variable (A : ShortComplex C) (hA : A.ShortExact)
  (P₁ : ProjectiveResolution A.X₁) (P₃ : ProjectiveResolution A.X₃)
  (K₂ : ChainComplex C ℕ) (f : P₁.complex ⟶ K₂) (g : K₂ ⟶ P₃.complex)
  (hfg : f ≫ g = 0)
  (hRows : ∀ n, ((ShortComplex.mk f g hfg).map (eval C (ComplexShape.down ℕ) n)).ShortExact)
  (π₂ : K₂ ⟶ (ChainComplex.single₀ C).obj A.X₂)
  (hleft : P₁.π ≫ (ChainComplex.single₀ C).map A.f = f ≫ π₂)
  (hright : π₂ ≫ (ChainComplex.single₀ C).map A.g = g ≫ P₃.π)

/-- The supplied chain row after applying the functor degreewise. -/
abbrev mappedSuppliedRow : ShortComplex (ChainComplex D ℕ) :=
  (ShortComplex.mk f g hfg).map (H.mapHomologicalComplex (ComplexShape.down ℕ))

/-- The actual original augmentation row mapped by prolongation and native single normalization.
-/
def mappedSuppliedAugmentationHom : mappedSuppliedRow H A P₁ P₃ K₂ f g hfg ⟶
    (A.map H).map (ChainComplex.single₀ D) :=
  (H.mapHomologicalComplex (ComplexShape.down ℕ)).mapShortComplex.map
      (suppliedAugmentationHom A P₁ P₃ K₂ f g hfg π₂ hleft hright) ≫
    (singleRowTransportIso H A).hom

include hRows in
/-- A homology-preserving functor maps the supplied chain row to a short exact row. -/
theorem mappedSuppliedRow_shortExact : (mappedSuppliedRow H A P₁ P₃ K₂ f g hfg).ShortExact :=
  (suppliedChainRow_shortExact A P₁ P₃ K₂ f g hfg hRows).map_of_exact
    (H.mapHomologicalComplex (ComplexShape.down ℕ))

include hRows in
/-- Every degree of the transported chain row is short exact. -/
theorem mappedSuppliedRows_shortExact (n : ℕ) :
    ((mappedSuppliedRow H A P₁ P₃ K₂ f g hfg).map (eval D (ComplexShape.down ℕ) n)).ShortExact :=
  (mappedSuppliedRow_shortExact H A P₁ P₃ K₂ f g hfg hRows).map
    (eval D (ComplexShape.down ℕ) n)

/-- The middle complex of the mapped resolution is the degreewise image of K₂. -/
theorem mappedMiddle_complex :
    (H.mapProjectiveResolution
      (ofDegreewiseShortExact A hA P₁ P₃ K₂ f g hfg hRows π₂ hleft hright)).complex =
      (H.mapHomologicalComplex (ComplexShape.down ℕ)).obj K₂ := rfl

/-- Native resolution transport retains the exact mapped supplied augmentation and single map.
-/
theorem mappedMiddle_π :
    (H.mapProjectiveResolution
      (ofDegreewiseShortExact A hA P₁ P₃ K₂ f g hfg hRows π₂ hleft hright)).π =
      (H.mapHomologicalComplex (ComplexShape.down ℕ)).map π₂ ≫
        (HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.down ℕ) 0).hom.app
          A.X₂ := rfl

/-- Mapping the middle resolution agrees with constructing it from the transported row. -/
theorem mappedMiddle_eq_transported :
    H.mapProjectiveResolution
        (ofDegreewiseShortExact A hA P₁ P₃ K₂ f g hfg hRows π₂ hleft hright) =
      ofDegreewiseShortExact (A.map H) (hA.map_of_exact H)
        (H.mapProjectiveResolution P₁) (H.mapProjectiveResolution P₃)
        ((H.mapHomologicalComplex (ComplexShape.down ℕ)).obj K₂)
        (mappedSuppliedRow H A P₁ P₃ K₂ f g hfg).f
        (mappedSuppliedRow H A P₁ P₃ K₂ f g hfg).g
        (mappedSuppliedRow H A P₁ P₃ K₂ f g hfg).zero
        (mappedSuppliedRows_shortExact H A P₁ P₃ K₂ f g hfg hRows)
        (mappedSuppliedAugmentationHom H A P₁ P₃ K₂ f g hfg π₂ hleft hright).τ₂
        (mappedSuppliedAugmentationHom H A P₁ P₃ K₂ f g hfg π₂ hleft hright).comm₁₂
        (mappedSuppliedAugmentationHom H A P₁ P₃ K₂ f g hfg π₂ hleft hright).comm₂₃ := by
  rfl

/-- The native mapped augmentation preserves its original homology comparison in every degree;
the inverse native single-complex map removes only the transport normalization. -/
theorem mappedMiddle_augmentation_homology (n : ℕ) :
    homologyMap (H.mapProjectiveResolution
        (ofDegreewiseShortExact A hA P₁ P₃ K₂ f g hfg hRows π₂ hleft hright)).π n ≫
      homologyMap ((HomologicalComplex.singleMapHomologicalComplex H
        (ComplexShape.down ℕ) 0).inv.app A.X₂) n ≫
        ((((ChainComplex.single₀ C).obj A.X₂).sc n).mapHomologyIso H).hom =
      ((K₂.sc n).mapHomologyIso H).hom ≫ H.map (homologyMap π₂ n) := by
  let e := (HomologicalComplex.singleMapHomologicalComplex H
    (ComplexShape.down ℕ) 0).app A.X₂
  have he : homologyMap e.hom n ≫ homologyMap e.inv n = 𝟙 _ := by
    rw [← homologyMap_comp, e.hom_inv_id, homologyMap_id]
  have hn := ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor C (ComplexShape.down ℕ) n).map π₂) H
  change homologyMap
      ((H.mapHomologicalComplex (ComplexShape.down ℕ)).map π₂ ≫ e.hom) n ≫
        homologyMap e.inv n ≫ _ = _
  rw [homologyMap_comp]
  calc
    _ = homologyMap ((H.mapHomologicalComplex (ComplexShape.down ℕ)).map π₂) n ≫
        (homologyMap e.hom n ≫ homologyMap e.inv n) ≫
          ((((ChainComplex.single₀ C).obj A.X₂).sc n).mapHomologyIso H).hom := by
      simp only [Category.assoc]
    _ = _ := by rw [he, Category.id_comp]; exact hn

end Supplied

end CategoryTheory.ProjectiveResolution
