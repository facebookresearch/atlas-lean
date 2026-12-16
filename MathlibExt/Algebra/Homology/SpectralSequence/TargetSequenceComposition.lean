/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetCoefficientCoherence
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetHomologyCoherence

/-! # Canonical identity and composition comparisons for mapped native spectral sequences

The page maps are the original native identity and composition comparison
maps on homological complexes. The canonical homology-comparison equations
supply their successor compatibility. Both isomorphisms are natural for the
original native spectral-sequence morphisms.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uE vE w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The mapped identity sequence is compared with the original
using the native page identity Iso. -/
def mapSpectralSequenceIdIso (X : SpectralSequence C c r₀) :
    (𝟭 C).mapSpectralSequence X ≅ X where
  hom :=
    { hom r hr := (mapHomologicalComplexIdIso C (c r)).hom.app (X.page r hr)
      comm r r' pq hrr' hr := by
        change homologyMap (𝟙 (X.page r hr)) pq ≫ (X.iso r r' pq hrr' hr).hom =
          (((HomologicalComplex.mapHomologyFunctorIso pq (𝟭 C)).app (X.page r hr)).hom ≫
            (X.iso r r' pq hrr' hr).hom) ≫ 𝟙 _
        simp only [homologyMap_id, HomologicalComplex.nativeMapHomologyFunctorIso_id_hom,
          Category.id_comp, Category.comp_id] }
  inv :=
    { hom r hr := (mapHomologicalComplexIdIso C (c r)).inv.app (X.page r hr)
      comm r r' pq hrr' hr := by
        change homologyMap (𝟙 (X.page r hr)) pq ≫
            (((HomologicalComplex.mapHomologyFunctorIso pq (𝟭 C)).app (X.page r hr)).hom ≫
              (X.iso r r' pq hrr' hr).hom) =
          (X.iso r r' pq hrr' hr).hom ≫ 𝟙 _
        simp only [homologyMap_id, HomologicalComplex.nativeMapHomologyFunctorIso_id_hom,
          Category.id_comp, Category.comp_id] }
  hom_inv_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.hom_ext
    intro pq
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _
  inv_hom_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.hom_ext
    intro pq
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _

/-- The identity comparison retains the original identity coordinate on every page. -/
@[simp]
theorem mapSpectralSequenceIdIso_hom_f (X : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    ((mapSpectralSequenceIdIso X).hom.hom r hr).f pq = 𝟙 _ := rfl

/-- The native identity sequence comparison respects every original native morphism. -/
theorem mapSpectralSequenceIdIso_naturality
    {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    (𝟭 C).mapSpectralSequenceMap φ ≫ (mapSpectralSequenceIdIso Y).hom =
      (mapSpectralSequenceIdIso X).hom ≫ φ := by
  apply SpectralSequence.hom_ext
  intro r hr
  exact (mapHomologicalComplexIdIso C (c r)).hom.naturality (φ.hom r hr)

variable (F : C ⥤ D) (G : D ⥤ E)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The two-step mapped sequence uses the native full-page composition Iso as its comparison. -/
def mapSpectralSequenceCompIso (X : SpectralSequence C c r₀) :
    G.mapSpectralSequence (F.mapSpectralSequence X) ≅ (F ⋙ G).mapSpectralSequence X where
  hom :=
    { hom r hr :=
        (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (c r)).hom.app (X.page r hr)
      comm r r' pq hrr' hr := by
        change homologyMap (𝟙 (((F ⋙ G).mapHomologicalComplex (c r)).obj (X.page r hr))) pq ≫
            (((HomologicalComplex.mapHomologyFunctorIso pq (F ⋙ G)).app (X.page r hr)).hom ≫
              G.map (F.map (X.iso r r' pq hrr' hr).hom)) =
          (((HomologicalComplex.mapHomologyFunctorIso pq G).app
              ((F.mapHomologicalComplex (c r)).obj (X.page r hr))).hom ≫
            G.map (((HomologicalComplex.mapHomologyFunctorIso pq F).app
              (X.page r hr)).hom ≫ F.map (X.iso r r' pq hrr' hr).hom)) ≫ 𝟙 _
        simp only [homologyMap_id, Category.id_comp, Category.comp_id,
          HomologicalComplex.nativeMapHomologyFunctorIso_comp_hom, G.map_comp,
          Category.assoc] }
  inv :=
    { hom r hr :=
        (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (c r)).inv.app (X.page r hr)
      comm r r' pq hrr' hr := by
        change homologyMap (𝟙 (((F ⋙ G).mapHomologicalComplex (c r)).obj (X.page r hr))) pq ≫
            (((HomologicalComplex.mapHomologyFunctorIso pq G).app
                ((F.mapHomologicalComplex (c r)).obj (X.page r hr))).hom ≫
              G.map (((HomologicalComplex.mapHomologyFunctorIso pq F).app
                (X.page r hr)).hom ≫ F.map (X.iso r r' pq hrr' hr).hom)) =
          (((HomologicalComplex.mapHomologyFunctorIso pq (F ⋙ G)).app (X.page r hr)).hom ≫
            G.map (F.map (X.iso r r' pq hrr' hr).hom)) ≫ 𝟙 _
        simp only [homologyMap_id, Category.id_comp, Category.comp_id,
          HomologicalComplex.nativeMapHomologyFunctorIso_comp_hom, G.map_comp,
          Category.assoc] }
  hom_inv_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.hom_ext
    intro pq
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _
  inv_hom_id := by
    apply SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.hom_ext
    intro pq
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _

/-- The actual composition comparison has the original identity coordinate map. -/
@[simp]
theorem mapSpectralSequenceCompIso_hom_f (X : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    ((mapSpectralSequenceCompIso F G X).hom.hom r hr).f pq = 𝟙 _ := rfl

/-- Native full-page composition comparisons respect the original native morphisms. -/
theorem mapSpectralSequenceCompIso_naturality
    {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    G.mapSpectralSequenceMap (F.mapSpectralSequenceMap φ) ≫
        (mapSpectralSequenceCompIso F G Y).hom =
      (mapSpectralSequenceCompIso F G X).hom ≫ (F ⋙ G).mapSpectralSequenceMap φ := by
  apply SpectralSequence.hom_ext
  intro r hr
  exact (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (c r)).hom.naturality (φ.hom r hr)

end CategoryTheory.Functor

