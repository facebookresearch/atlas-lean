/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalHomologyCoefficientNaturality
public meta import Lean.Elab.Tactic.NormCast

/-!
# Original finite homology-image maps between cutoffs

The native homology map of an original partial-total inclusion induces the map
between its finite homology images. This map retains the original image inclusion
and factorization and is natural in the bicomplex. The existing finite filtration
coordinates identify it with the original filtration map.

Exact coefficient functors preserve these cutoff maps. Their compatibility with
an arbitrary noninvertible coefficient transformation follows from the original
image maps, the earned coefficient squares, and monic image inclusions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The actual homology map of the finite inclusion induces the native image map. -/
def partialTotalFiniteHomologyImageCutoffMap
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    image (HomologicalComplex.homologyMap (K.partialTotalι p) n) ⟶
      image (HomologicalComplex.homologyMap (K.partialTotalι q) n) :=
  image.map (Arrow.homMk'
    (HomologicalComplex.homologyMap (K.partialTotalMap h) n) (𝟙 _)
    (by rw [Category.comp_id, ← HomologicalComplex.homologyMap_comp,
      K.partialTotalMap_comp_partialTotalι]))

/-- The finite image cutoff map retains the original image inclusion. -/
@[reassoc]
theorem partialTotalFiniteHomologyImageCutoffMap_ι (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    partialTotalFiniteHomologyImageCutoffMap K n h ≫
        image.ι (HomologicalComplex.homologyMap (K.partialTotalι q) n) =
      image.ι (HomologicalComplex.homologyMap (K.partialTotalι p) n) := by
  unfold partialTotalFiniteHomologyImageCutoffMap
  rw [image.map_ι, Category.comp_id]

/-- The cutoff map preserves the original factor-through-image projection. -/
@[reassoc]
theorem partialTotalFiniteHomologyImageCutoffMap_factor
    (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    factorThruImage (HomologicalComplex.homologyMap (K.partialTotalι p) n) ≫
        partialTotalFiniteHomologyImageCutoffMap K n h =
      HomologicalComplex.homologyMap (K.partialTotalMap h) n ≫
        factorThruImage (HomologicalComplex.homologyMap (K.partialTotalι q) n) := by
  unfold partialTotalFiniteHomologyImageCutoffMap
  exact image.factor_map _

/-- Identity cutoff transport is the identity of the original finite homology image. -/
@[simp]
theorem partialTotalFiniteHomologyImageCutoffMap_refl (n p : ℕ) :
    partialTotalFiniteHomologyImageCutoffMap K n (le_refl p) = 𝟙 _ := by
  apply (cancel_mono (image.ι (HomologicalComplex.homologyMap (K.partialTotalι p) n))).1
  simp only [partialTotalFiniteHomologyImageCutoffMap_ι, Category.id_comp]

/-- Consecutive cutoff maps compose to the original map for the composite inequality. -/
@[reassoc]
theorem partialTotalFiniteHomologyImageCutoffMap_comp
    (n : ℕ) {p q s : ℕ} (hpq : p ≤ q) (hqs : q ≤ s) :
    partialTotalFiniteHomologyImageCutoffMap K n hpq ≫
        partialTotalFiniteHomologyImageCutoffMap K n hqs =
      partialTotalFiniteHomologyImageCutoffMap K n (hpq.trans hqs) := by
  apply (cancel_mono (image.ι (HomologicalComplex.homologyMap (K.partialTotalι s) n))).1
  simp only [Category.assoc, partialTotalFiniteHomologyImageCutoffMap_ι,
    partialTotalFiniteHomologyImageCutoffMap_ι_assoc]

/-- Original bicomplex coefficient maps commute with finite cutoff transport. -/
@[reassoc]
theorem partialTotalFiniteHomologyImageCutoffMap_bicomplex_naturality
    (φ : K ⟶ L) (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    partialTotalFiniteHomologyImageMap φ n p ≫
        partialTotalFiniteHomologyImageCutoffMap L n h =
      partialTotalFiniteHomologyImageCutoffMap K n h ≫
        partialTotalFiniteHomologyImageMap φ n q := by
  apply (cancel_mono (image.ι (HomologicalComplex.homologyMap (L.partialTotalι q) n))).1
  simp only [Category.assoc, partialTotalFiniteHomologyImageCutoffMap_ι,
    partialTotalFiniteHomologyImageMap_ι,
    partialTotalFiniteHomologyImageCutoffMap_ι_assoc]

/-- The existing finite filtration/image coordinate intertwines the original
filtration cutoff map with the actual finite image cutoff map. -/
@[reassoc]
theorem partialTotalHomologyFiltrationObjIsoImage_hom_cutoff_naturality
    (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    (K.partialTotalHomologyFiltration n).diagram.map
        (homOfLE (show ((p : ℤ) : EInt) ≤ ((q : ℤ) : EInt) by exact_mod_cast h)) ≫
        (K.partialTotalHomologyFiltrationObjIsoImage n q).hom =
      (K.partialTotalHomologyFiltrationObjIsoImage n p).hom ≫
        partialTotalFiniteHomologyImageCutoffMap K n h := by
  apply (cancel_mono (image.ι (HomologicalComplex.homologyMap (K.partialTotalι q) n))).1
  simp only [Category.assoc, partialTotalFiniteHomologyImageCutoffMap_ι,
    K.partialTotalHomologyFiltrationObjIsoImage_hom_comp_ι]
  exact K.partialTotalHomologyFiltration_map_comp_ι n (by exact_mod_cast h)

section Coefficients

variable {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exact coefficient coordinates commute with the original finite image cutoff maps. -/
@[reassoc]
theorem mapPartialTotalFiniteHomologyImageIso_hom_cutoff_naturality
    (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    F.map (partialTotalFiniteHomologyImageCutoffMap K n h) ≫
        (mapPartialTotalFiniteHomologyImageIso F K n q).hom =
      (mapPartialTotalFiniteHomologyImageIso F K n p).hom ≫
        partialTotalFiniteHomologyImageCutoffMap (mapBicomplex F K) n h := by
  apply (cancel_mono (image.ι (HomologicalComplex.homologyMap
    ((mapBicomplex F K).partialTotalι q) n))).1
  simp only [Category.assoc, mapPartialTotalFiniteHomologyImageIso_hom_ι,
    partialTotalFiniteHomologyImageCutoffMap_ι,
    mapPartialTotalFiniteHomologyImageIso_hom_ι_assoc]
  rw [← Category.assoc, ← F.map_comp, partialTotalFiniteHomologyImageCutoffMap_ι]

/-- Exact coefficient coordinates preserve successive maps of the original finite filtration. -/
@[reassoc]
theorem mapPartialTotalFiniteHomologyFiltrationObjIso_hom_cutoff_naturality
    (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    F.map ((K.partialTotalHomologyFiltration n).diagram.map
        (homOfLE (show ((p : ℤ) : EInt) ≤ ((q : ℤ) : EInt) by exact_mod_cast h))) ≫
        (mapPartialTotalFiniteHomologyFiltrationObjIso F K n q).hom =
      (mapPartialTotalFiniteHomologyFiltrationObjIso F K n p).hom ≫
        ((mapBicomplex F K).partialTotalHomologyFiltration n).diagram.map
          (homOfLE (show ((p : ℤ) : EInt) ≤ ((q : ℤ) : EInt) by exact_mod_cast h)) := by
  apply (cancel_mono
    (((mapBicomplex F K).partialTotalHomologyFiltration n).ι.app ((q : ℤ) : EInt))).1
  simp only [Category.assoc, mapPartialTotalFiniteHomologyFiltrationObjIso_hom_ι,
    (mapBicomplex F K).partialTotalHomologyFiltration_map_comp_ι,
    mapPartialTotalFiniteHomologyFiltrationObjIso_hom_ι_assoc]
  rw [← Category.assoc, ← F.map_comp, K.partialTotalHomologyFiltration_map_comp_ι]

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (α : F ⟶ G)

local notation "β" =>
  ((α.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).app K

/-- Cutoff and arbitrary exact coefficient transformation give the same original
finite image route. The square is earned from the actual two-variable image maps. -/
@[reassoc]
theorem mapPartialTotalFiniteHomologyImage_cutoff_coefficient_square
    (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    α.app (image (HomologicalComplex.homologyMap (K.partialTotalι p) n)) ≫
        G.map (partialTotalFiniteHomologyImageCutoffMap K n h) ≫
        (mapPartialTotalFiniteHomologyImageIso G K n q).hom =
      (mapPartialTotalFiniteHomologyImageIso F K n p).hom ≫
        partialTotalFiniteHomologyImageCutoffMap (mapBicomplex F K) n h ≫
        partialTotalFiniteHomologyImageMap β n q := by
  rw [mapPartialTotalFiniteHomologyImageIso_hom_cutoff_naturality G,
    mapPartialTotalFiniteHomologyImageIso_hom_coefficient_naturality_assoc F G α K,
    partialTotalFiniteHomologyImageCutoffMap_bicomplex_naturality]

end Coefficients

end HomologicalComplex₂
