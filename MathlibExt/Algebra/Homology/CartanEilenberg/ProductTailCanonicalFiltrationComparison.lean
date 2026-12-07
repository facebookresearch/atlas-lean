/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexProductFiltration.TailComparisonSupport
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalCochainTruncationFiltration
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntProductTotalBoundedDerivedComparison

/-!
# The CE product-tail filtration and the canonical truncation filtration

For a strictly bounded-below input with supplied injective Cartan--Eilenberg
data, its coefficient product total computes canonical hypercohomology by the
augmentation-compatible bounded-model comparison. The independent CE
filtration is the image of the second-coordinate product-tail inclusion.

To compare a cut with the canonical filtration, the inputs are CE models of
the actual upper and lower smart truncations and bicomplex lifts of their
literal inclusion and projection, with their augmentation squares. The
lower model's column-zero field makes the relevant tail cohomology vanish.
The upper model's column-zero field makes its tail map epimorphic on the
boundary cohomology degree. These two computations give the two inclusions
between the filtration subobjects and construct their comparison isomorphism.

No filtration equality, page isomorphism or filtered-model isomorphism is an
input. The existence of the two certified truncation lifts remains explicit;
a quasi-isomorphism of complete total models alone does not provide them.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- An upper smart truncation preserves a genuine strict lower term bound. -/
theorem isStrictlyGE_truncLE_of_isStrictlyGE (A : CochainComplex C ℤ)
    (b q : ℤ) [A.IsStrictlyGE b] : (A.truncLE q).IsStrictlyGE b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro r hr
  exact IsZero.of_mono ((A.ιTruncLE q).f r) (A.isZero_of_isStrictlyGE b r hr)

namespace InjectiveCartanEilenbergResolutionInt

variable {A : CochainComplex C ℤ}

/-- CE lifts of the two actual cochain smart-truncation maps at a cut.
The records contain augmentations and all original CE resolution data. -/
structure SmartTruncationLiftData
    (P : InjectiveCartanEilenbergResolutionInt A) (q : ℤ) where
  upper : InjectiveCartanEilenbergResolutionInt (A.truncLE q)
  lower : InjectiveCartanEilenbergResolutionInt (A.truncGE (q + 1))
  upperLift : P.bicomplex ⟶ upper.bicomplex
  lowerLift : lower.bicomplex ⟶ P.bicomplex
  upper_augmentation : colZeroMap upperLift ≫ upper.aug =
    P.aug ≫ (HomologicalComplex.opFunctor C (.up ℤ)).map (A.ιTruncLE q).op
  lower_augmentation : colZeroMap lowerLift ≫ P.aug =
    lower.aug ≫ (HomologicalComplex.opFunctor C (.up ℤ)).map (A.πTruncGE (q + 1)).op

section Coefficients

variable [EnoughInjectives C] [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Cᵒᵖ]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Dᵒᵖ]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op]

local notation "Q" => (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ LD)
local notation "HT" => DerivedCategory.homologyFunctor D

/-- The independent CE filtration uses the actual product-tail inclusion. -/
def coefficientProductTailFiltration
    (P : InjectiveCartanEilenbergResolutionInt A)
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)] (n p : ℤ) :
    Subobject ((F.rightMappedTotalInt A P).homology n) :=
  (F.op.mapBicomplexInt P.bicomplex).productTotalTailHomologyFiltration n p

/-- The constructed CE comparison, read on the literal localization of the input cochain complex. -/
def productTotalCanonicalCochainCohomologyIso
    (P : InjectiveCartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n : ℤ) :
    (F.rightMappedTotalInt A P).homology n ≅ (HT n).obj (RF.obj (Q.obj A)) :=
  mappedProductTotalCanonicalCohomologyIso F P b n ≪≫
    F.canonicalCochainInputCohomologyIso A n

/-- The same comparison identifies a certified CE map with the actual localized input map. -/
@[reassoc]
theorem productTotalCanonicalCochainCohomologyIso_naturality
    {B : CochainComplex C ℤ}
    (P : InjectiveCartanEilenbergResolutionInt A)
    (S : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [S.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt S.bicomplex).HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : S.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = S.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] (n : ℤ) :
    homologyMap (mappedProductTotalComplexMap F P S w) n ≫
        (productTotalCanonicalCochainCohomologyIso F S b' n).hom =
      (productTotalCanonicalCochainCohomologyIso F P b n).hom ≫
        (HT n).map (RF.map (Q.map f)) := by
  dsimp only [productTotalCanonicalCochainCohomologyIso, Iso.trans_hom]
  rw [← Category.assoc, mappedProductTotalCanonicalCohomologyIso_naturality
    F P S f w hw b b' n, Category.assoc]
  have h := congrArg (fun g => (HT n).map (RF.map g))
    ((DerivedCategory.quotientCompQhIso C).hom.naturality f)
  simp only [Functor.map_comp, Functor.comp_map] at h
  rw [h, ← Category.assoc]

variable (P : InjectiveCartanEilenbergResolutionInt A)
  [P.bicomplex.HasTotal (.down ℤ)]
  [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
  (b : ℤ) [A.IsStrictlyGE b]

/-- Column-zero CE data earns first-coordinate support after applying the coefficient functor. -/
theorem coefficient_bicomplex_lower_support (q r : ℤ) (hq : q < b) :
    IsZero (((F.op.mapBicomplexInt P.bicomplex).X q).X r) :=
  F.op.map_isZero (P.col_zero q (A.isZero_of_isStrictlyGE b q hq).op r)

/-- The CE product-tail filtration is zero beyond its genuine diagonal bound. -/
theorem coefficientProductTailFiltration_upperEndpoint (n p : ℤ) (hp : n < b + p) :
    coefficientProductTailFiltration F P n p = ⊥ := by
  have hz := (F.op.mapBicomplexInt P.bicomplex).
    isZero_productTotalTail_homology_of_lower_bound b p n
      (fun q r hq => coefficient_bicomplex_lower_support F P b q r hq) hp
  dsimp only [coefficientProductTailFiltration, productTotalTailHomologyFiltration]
  rw [hz.eq_zero_of_src (homologyMap
    ((F.op.mapBicomplexInt P.bicomplex).productTotalTailToTotal p) n), imageSubobject_zero]

/-- The CE product-tail filtration is the full total cohomology at every nonpositive cut. -/
theorem coefficientProductTailFiltration_nonpositive (n p : ℤ) (hp : p ≤ 0) :
    coefficientProductTailFiltration F P n p = ⊤ := by
  letI := (F.op.mapBicomplexInt P.bicomplex).isIso_productTotalTailToTotal_of_nonpositive
    (fun q r hr => F.op.map_isZero (P.vanishes q r hr)) p hp
  dsimp only [coefficientProductTailFiltration, productTotalTailHomologyFiltration]
  exact ceComparison_imageSubobject_eq_top_of_epi _

variable (n p : ℤ) (L : SmartTruncationLiftData P (n - p))
  [L.upper.bicomplex.HasTotal (.down ℤ)] [L.lower.bicomplex.HasTotal (.down ℤ)]
  [(F.op.mapBicomplexInt L.upper.bicomplex).HasTotal (.down ℤ)]
  [(F.op.mapBicomplexInt L.lower.bicomplex).HasTotal (.down ℤ)]

/-- The lower smart-truncation CE tail has zero cohomology in the cut's total degree.
Its support is earned from the original CE column-zero field. -/
theorem smartTruncation_lower_tail_isZero :
    IsZero (((F.op.mapBicomplexInt L.lower.bicomplex).productTotalTail p).homology n) :=
  (F.op.mapBicomplexInt L.lower.bicomplex).isZero_productTotalTail_homology_of_lower_bound
    (n - p + 1) p n (fun q r hq => F.op.map_isZero
      (L.lower.col_zero q ((A.truncGE (n - p + 1)).
        isZero_of_isStrictlyGE (n - p + 1) q hq).op r)) (by omega)

/-- The upper smart-truncation CE tail surjects onto its full total cohomology
at the boundary degree, by the actual two consecutive degree maps. -/
theorem smartTruncation_upper_tail_epi :
    Epi (homologyMap ((F.op.mapBicomplexInt L.upper.bicomplex).
      productTotalTailToTotal p) n) :=
  (F.op.mapBicomplexInt L.upper.bicomplex).productTotalTailToTotal_homology_epi_of_upper_bound
    (n - p) p n (fun q r hq => F.op.map_isZero
      (L.upper.col_zero q ((A.truncLE (n - p)).
        isZero_of_isStrictlyLE (n - p) q hq).op r)) (by omega)

/-- The actual CE-tail inclusion followed by the model comparison and lower
smart-truncation restriction is zero, using the certified lower lift. -/
theorem productTail_comparison_lowerRestriction_zero :
    homologyMap ((F.op.mapBicomplexInt P.bicomplex).productTotalTailToTotal p) n ≫
        (productTotalCanonicalCochainCohomologyIso F P b n).hom ≫
        F.canonicalCochainLowerRestriction A n p = 0 := by
  let w := F.op.mapBicomplexIntFunctor.map L.lowerLift
  have ht := congrArg (fun f => homologyMap f n)
    (productTotalTailMapOfHom_toTotal w p)
  simp only [homologyMap_comp] at ht
  have he := productTotalCanonicalCochainCohomologyIso_naturality F P L.lower
    (A.πTruncGE (n - p + 1)) L.lowerLift L.lower_augmentation b (n - p + 1) n
  have hz := smartTruncation_lower_tail_isZero F P n p L
  change _ ≫ _ ≫ (HT n).map (RF.map (Q.map (A.πTruncGE (n - p + 1)))) = _
  rw [Category.assoc, ← he, ← Category.assoc]
  change (homologyMap ((F.op.mapBicomplexInt P.bicomplex).productTotalTailToTotal p) n ≫
      homologyMap (productTotalMapOfHom w) n) ≫ _ = 0
  rw [← ht, hz.eq_zero_of_tgt (homologyMap (productTotalTailMapOfHom w p) n),
    Category.zero_comp, Category.zero_comp]

/-- The transported independent CE filtration is contained in the canonical truncation kernel. -/
theorem productTailFiltration_le_canonical :
    (Subobject.map (productTotalCanonicalCochainCohomologyIso F P b n).hom).obj
        (coefficientProductTailFiltration F P n p) ≤ F.canonicalCochainUpperFiltration A n p := by
  let f := homologyMap ((F.op.mapBicomplexInt P.bicomplex).productTotalTailToTotal p) n ≫
    (productTotalCanonicalCochainCohomologyIso F P b n).hom
  rw [coefficientProductTailFiltration, productTotalTailHomologyFiltration,
    ceComparison_map_imageSubobject, F.canonicalCochainUpperFiltration_eq_kernel]
  apply le_kernelSubobject
  apply zero_of_epi_comp (factorThruImageSubobject f)
  rw [← Category.assoc, imageSubobject_arrow_comp]
  simpa only [f, Category.assoc] using productTail_comparison_lowerRestriction_zero F P b n p L

/-- The upper truncation's cohomology image is contained in the CE filtration,
because its actual upper tail surjects and the certified lift preserves tails. -/
theorem canonical_le_productTailFiltration :
    F.canonicalCochainUpperFiltration A n p ≤
      (Subobject.map (productTotalCanonicalCochainCohomologyIso F P b n).hom).obj
        (coefficientProductTailFiltration F P n p) := by
  letI := CochainComplex.isStrictlyGE_truncLE_of_isStrictlyGE A b (n - p)
  letI := smartTruncation_upper_tail_epi F P n p L
  let w := F.op.mapBicomplexIntFunctor.map L.upperLift
  let t := homologyMap ((F.op.mapBicomplexInt L.upper.bicomplex).productTotalTailToTotal p) n
  let g := homologyMap (mappedProductTotalComplexMap F L.upper P L.upperLift) n
  let e := (productTotalCanonicalCochainCohomologyIso F P b n).hom
  have he := productTotalCanonicalCochainCohomologyIso_naturality F L.upper P
    (A.ιTruncLE (n - p)) L.upperLift L.upper_augmentation b b n
  have ht := congrArg (fun f => homologyMap f n) (productTotalTailMapOfHom_toTotal w p)
  simp only [homologyMap_comp] at ht
  rw [coefficientProductTailFiltration, productTotalTailHomologyFiltration,
    ceComparison_map_imageSubobject]
  change imageSubobject ((HT n).map (RF.map (Q.map (A.ιTruncLE (n - p))))) ≤ _
  calc
    _ = imageSubobject ((productTotalCanonicalCochainCohomologyIso F L.upper b n).hom ≫
        (HT n).map (RF.map (Q.map (A.ιTruncLE (n - p))))) :=
      (ceComparison_imageSubobject_comp_epi _ _).symm
    _ = imageSubobject (g ≫ e) := by rw [he]
    _ = imageSubobject (t ≫ (g ≫ e)) := (ceComparison_imageSubobject_comp_epi t _).symm
    _ = imageSubobject (homologyMap (productTotalTailMapOfHom w p) n ≫
        (homologyMap ((F.op.mapBicomplexInt P.bicomplex).productTotalTailToTotal p) n ≫ e)) := by
      rw [← Category.assoc, ← ht, Category.assoc]
    _ ≤ _ := imageSubobject_comp_le _ _

/-- The two actual truncation lifts prove equality of the filtration subobjects. -/
theorem productTailFiltration_eq_canonical :
    (Subobject.map (productTotalCanonicalCochainCohomologyIso F P b n).hom).obj
        (coefficientProductTailFiltration F P n p) = F.canonicalCochainUpperFiltration A n p :=
  le_antisymm (productTailFiltration_le_canonical F P b n p L)
    (canonical_le_productTailFiltration F P b n p L)

/-- The comparison of filtration objects is constructed from the original image
and its augmentation/model map; its isomorphism conclusion is earned by both containments. -/
def productTailCanonicalFiltrationIso :
    (coefficientProductTailFiltration F P n p : D) ≅
      (F.canonicalCochainUpperFiltration A n p : D) :=
  (imageSubobjectCompIso
    (homologyMap ((F.op.mapBicomplexInt P.bicomplex).productTotalTailToTotal p) n)
    (productTotalCanonicalCochainCohomologyIso F P b n).hom).symm ≪≫
      Subobject.isoOfEq _ _ (by
        simpa [coefficientProductTailFiltration, productTotalTailHomologyFiltration,
          ceComparison_map_imageSubobject] using productTailFiltration_eq_canonical F P b n p L)

/-- Its inclusion square retains the literal CE tail image and the actual canonical comparison. -/
@[reassoc]
theorem productTailCanonicalFiltrationIso_arrow :
    (productTailCanonicalFiltrationIso F P b n p L).hom ≫
        (F.canonicalCochainUpperFiltration A n p).arrow =
      (coefficientProductTailFiltration F P n p).arrow ≫
        (productTotalCanonicalCochainCohomologyIso F P b n).hom := by
  simp only [productTailCanonicalFiltrationIso, Iso.trans_hom, Iso.symm_hom,
    Subobject.isoOfEq_hom, Category.assoc, Subobject.ofLE_arrow,
    imageSubobjectCompIso_inv_arrow]

/-- An actual CE-tail cohomology class reaches canonical cohomology through
the constructed image comparison, with the same tail inclusion and model map. -/
@[reassoc]
theorem productTailCanonicalFiltrationIso_tailClass :
    factorThruImageSubobject
        (homologyMap ((F.op.mapBicomplexInt P.bicomplex).productTotalTailToTotal p) n) ≫
        (productTailCanonicalFiltrationIso F P b n p L).hom ≫
        (F.canonicalCochainUpperFiltration A n p).arrow =
      homologyMap ((F.op.mapBicomplexInt P.bicomplex).productTotalTailToTotal p) n ≫
        (productTotalCanonicalCochainCohomologyIso F P b n).hom := by
  rw [Category.assoc, productTailCanonicalFiltrationIso_arrow,
    ← Category.assoc, imageSubobject_arrow_comp]

/-- The same equality holds in the original bounded-to-total P1 chart. -/
theorem productTailFiltration_eq_bounded_canonical :
    (Subobject.map (mappedProductTotalCanonicalCohomologyIso F P b n).hom).obj
        (coefficientProductTailFiltration F P n p) =
      F.boundedModelCanonicalFiltration (Functor.boundedComplexDerivedPlus A b) n p := by
  apply Subobject.map_obj_injective (F.canonicalCochainInputCohomologyIso A n).hom
  rw [← Subobject.map_comp]
  change (Subobject.map (productTotalCanonicalCochainCohomologyIso F P b n).hom).obj
      (coefficientProductTailFiltration F P n p) = _
  rw [productTailFiltration_eq_canonical F P b n p L,
    F.canonicalCochainUpperFiltration_eq_bounded_transport A b n p]

end Coefficients

end InjectiveCartanEilenbergResolutionInt

end CochainComplex
