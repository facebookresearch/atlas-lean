/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedOriginalTotalPostnikovUnitImage

/-!
# Original augmentation images and the native bounded unit

Let $C,D$ be abelian categories, let $F:C\to D$ be additive, and let
$K=A^{\mathrm{unop}}$ be the original bounded cochain input. Write $Q_CK$ for its
actual derived-category image. The original bounded total comparison carries
the image of its original augmentation to the image of the native right-derived unit. The comparison
preserves the factorization map from ordinary source homology and the image
inclusion into the actual target. Consequently vanishing and monomorphism
properties of the original augmentation are equivalent to the same properties
of the native unit, without any exactness assumption on the additive functor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC wC uD vD wD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [EnoughInjectives C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))
  (A : ChainComplex Cᵒᵖ ℤ) (hA : ∀ i : ℤ, i < bound → IsZero (A.X i))
  (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)

variable (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
  (hR : ∀ q : ℤ, (R q).complex = B q)
  (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
  (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
  (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q)
  (hI : ∀ p q : ℤ, Injective (unop ((M.X p).X q)))

local notation "K" => boundedOriginalProductTotalInputPlus bound A hA
local notation "JD" => boundedOriginalProductTotalPlus (mappedOriginalBicomplex F M)
  (mappedOriginalBicomplex_negative F M hneg) bound
  (mappedOriginalBicomplex_below F M bound hbelow)
local notation "hF" n => boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
local notation "uF" => boundedOriginalMappedProductTotalAugmentation
  F M hneg bound hbelow A hA α w
local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "PF" n a l => F.nativeRightDerivedFinitePostnikovFiltration (QC.obj K) n a l

local notation "ηF" n => F.rightDerivedPlusCohomologyUnit K n
local notation "eI" n => boundedOriginalTotalAugmentationImageIso
  F M hneg bound hbelow A hA α w R hR π hπ hzero hI n

/-- **Image factor from the original source homology.** With the categories,
recorded resolutions, support and augmentation fixed above, the computed image
comparison sends the factorization of $H^n(u_F)$ to the factorization of the
native unit $\eta_F^n$, retaining the identity on $H^n(F(K))$.

Source: derived here. -/
lemma boundedOriginalTotalAugmentationImageIso_factor (n : ℤ) :
    factorThruImage (homologyMap uF.hom n) ≫ (eI n).hom = factorThruImage (ηF n) := by
  change factorThruImage (homologyMap uF.hom n) ≫
    image.map (Arrow.isoMk (Iso.refl _) (hF n) _).hom = _
  simpa only [Arrow.isoMk_hom_left, Iso.refl_hom, Category.id_comp] using
    image.factor_map (Arrow.isoMk (Iso.refl _) (hF n) (by
      simpa only [Iso.refl_hom, Category.id_comp] using
        (boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso_unit
          F M hneg bound hbelow A hA α w R hR π hπ hzero hI n).symm)).hom

/-- **Image inclusion in the computed target.** Let $j_u$ and $j_\eta$ be the
image inclusions of the original mapped augmentation and the native unit.
Then $e_I\gg j_\eta=j_u\gg e_n$, where both comparisons are computed from the
same original bounded double complex.

Source: derived here. -/
lemma boundedOriginalTotalAugmentationImageIso_ι (n : ℤ) :
    (eI n).hom ≫ image.ι (ηF n) = image.ι (homologyMap uF.hom n) ≫ (hF n).hom := by
  change image.map (Arrow.isoMk (Iso.refl _) (hF n) _).hom ≫ image.ι (ηF n) = _
  simpa only [Arrow.isoMk_hom_right] using
    image.map_ι (Arrow.isoMk (Iso.refl _) (hF n) (by
      simpa only [Iso.refl_hom, Category.id_comp] using
        (boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso_unit
          F M hneg bound hbelow A hA α w R hR π hπ hzero hI n).symm)).hom

/-- **Original augmentation vanishes exactly with the native unit.** For every
integer $n$, the original map $H^n(u_F)$ is zero if and only if the actual native
unit on the same original source is zero. The computed target comparison is an
isomorphism; it is not an additional model hypothesis.

Source: derived here. -/
lemma boundedOriginalTotalAugmentation_homology_zero_iff (n : ℤ) :
    homologyMap uF.hom n = 0 ↔ ηF n = 0 := by
  have h := boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso_unit
    F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
  constructor
  · intro hz
    rw [hz, zero_comp] at h
    exact h.symm
  · intro hz
    apply (cancel_mono (hF n).hom).1
    rw [h, hz, zero_comp]

/-- **Monomorphism of the original augmentation and unit.** The original map
on degree-$n$ homology is monic exactly when the native unit is monic. This
follows from their actual factorization through the computed target isomorphism.

Source: derived here. -/
lemma boundedOriginalTotalAugmentation_homology_mono_iff (n : ℤ) :
    Mono (homologyMap uF.hom n) ↔ Mono (ηF n) := by
  have h := boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso_unit
    F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
  constructor
  · intro hm
    letI := hm
    rw [← h]
    infer_instance
  · intro hm
    letI := hm
    haveI : Mono (homologyMap uF.hom n ≫ (hF n).hom) := by
      rw [h]
      infer_instance
    exact mono_of_mono (homologyMap uF.hom n) (hF n).hom

/-- **Epimorphism of the original augmentation and unit.** For every integer
$n$, the original augmentation on homology is epic exactly when the native unit
is epic. Postcomposition by its computed target isomorphism preserves this
property, independently of exactness of $F$.

Source: derived here. -/
lemma boundedOriginalTotalAugmentation_homology_epi_iff (n : ℤ) :
    Epi (homologyMap uF.hom n) ↔ Epi (ηF n) := by
  have h := boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso_unit
    F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
  constructor
  · intro he
    letI := he
    rw [← h]
    infer_instance
  · intro he
    letI := he
    haveI : Epi (homologyMap uF.hom n ≫ (hF n).hom) := by
      rw [h]
      infer_instance
    exact (epi_comp_iff_of_isIso (homologyMap uF.hom n) (hF n).hom).1 inferInstance

/-- **An isomorphism precisely at the actual unit degrees.** The original
augmentation on degree-$n$ homology is an isomorphism if and only if the native
unit in that same degree is an isomorphism. Both maps are already constructed;
this statement neither assumes a model comparison nor asserts convergence.

Source: derived here. -/
lemma boundedOriginalTotalAugmentation_homology_isIso_iff (n : ℤ) :
    IsIso (homologyMap uF.hom n) ↔ IsIso (ηF n) := by
  have h := boundedOriginalMappedProductTotalRightDerivedPlusHomologyIso_unit
    F M hneg bound hbelow A hA α w R hR π hπ hzero hI n
  have h' : homologyMap uF.hom n = ηF n ≫ (hF n).inv := by
    calc
      _ = homologyMap uF.hom n ≫ ((hF n).hom ≫ (hF n).inv) := by
        rw [Iso.hom_inv_id, Category.comp_id]
      _ = _ := by rw [← Category.assoc, h]
  constructor
  · intro hi
    letI := hi
    rw [← h]
    infer_instance
  · intro hi
    letI := hi
    rw [h']
    infer_instance

end HomologicalComplex₂
