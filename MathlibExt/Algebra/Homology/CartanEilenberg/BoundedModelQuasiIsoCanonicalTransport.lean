/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntProductTotalBoundedDerivedComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedModelQuasiIsoCanonicalTransport

/-!
# Certified CE maps and the bounded-model hypercohomology transport

A certified map of injective Cartan--Eilenberg resolutions determines a
map of their coefficient product totals. For inputs with specified strict
termwise lower bounds, the augmentation-compatible comparison identifies its
cohomology map with the canonical right-derived map of the input. If that
input map is a quasi-isomorphism, this proves that the given coefficient
product-total map is a quasi-isomorphism, for an additive coefficient functor
preserving the stated product fibers.

Both directions of the cohomology isomorphism are expressed through the same
CE comparison and localized input map. These formulas transport the canonical
smart-truncation filtration to the CE cohomology object and preserve its
subobjects under the certified map. This is transport of the truncation
filtration along the constructed CE comparison; comparison with a separately
constructed CE spectral sequence's filtration requires its own page maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Cᵒᵖ]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Dᵒᵖ]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op]
  {A B : CochainComplex C ℤ}

local notation "HP" => DerivedCategory.Plus.homologyFunctor D
local notation "HT" => DerivedCategory.homologyFunctor D
local notation "R" => F.canonicalTotalRightDerivedOnPlus

variable (P : InjectiveCartanEilenbergResolutionInt A)
  (Q : InjectiveCartanEilenbergResolutionInt B)
  [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
  [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
  [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
  (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
  (hw : colZeroMap w ≫ P.aug = Q.aug ≫
    (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
  (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b']

/-- The actual CE cohomology map is conjugate to the localized bounded-derived input map. -/
theorem mappedProductTotalMap_bounded_transport (n : ℤ) :
    HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n =
      (mappedProductTotalBoundedCohomologyIso F P b n).hom ≫
        (HP n).map (F.rightDerivedFunctorPlus.map
          (Functor.boundedComplexDerivedPlusMap f b b')) ≫
        (mappedProductTotalBoundedCohomologyIso F Q b' n).inv := by
  apply (cancel_mono (mappedProductTotalBoundedCohomologyIso F Q b' n).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    mappedProductTotalBoundedCohomologyIso_naturality F P Q f w hw b b' n

/-- A quasi-isomorphism of inputs makes this given CE cohomology map invertible. -/
theorem mappedProductTotalMap_homology_isIso [QuasiIso f] (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n) := by
  letI := Functor.boundedComplexDerivedPlusMap_isIso f b b'
  rw [mappedProductTotalMap_bounded_transport F P Q f w hw b b' n]
  infer_instance

/-- Every cohomology degree of the given coefficient product-total map is invertible. -/
theorem mappedProductTotalMap_quasiIso [QuasiIso f] :
    QuasiIso (mappedProductTotalComplexMap F P Q w) := by
  rw [HomologicalComplex.quasiIso_iff]
  intro n
  rw [HomologicalComplex.quasiIsoAt_iff]
  exact mappedProductTotalMap_homology_isIso F P Q f w hw b b' n

/-- The cohomology isomorphism has the literal certified coefficient product-total map as hom. -/
def mappedProductTotalBoundedModelQuasiIsoCohomologyIso [QuasiIso f] (n : ℤ) :
    (F.rightMappedTotalInt A P).homology n ≅ (F.rightMappedTotalInt B Q).homology n := by
  letI := mappedProductTotalMap_homology_isIso F P Q f w hw b b' n
  exact asIso (HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n)

@[simp]
theorem mappedProductTotalBoundedModelQuasiIsoCohomologyIso_hom [QuasiIso f] (n : ℤ) :
    (mappedProductTotalBoundedModelQuasiIsoCohomologyIso F P Q f w hw b b' n).hom =
      HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n := rfl

/-- The canonical total chart identifies the same cohomology map, with both bounds retained. -/
theorem mappedProductTotalMap_canonical_transport (n : ℤ) :
    HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n =
      (mappedProductTotalCanonicalCohomologyIso F P b n).hom ≫
        (HT n).map (R.map (Functor.boundedComplexDerivedPlusMap f b b')) ≫
        (mappedProductTotalCanonicalCohomologyIso F Q b' n).inv := by
  apply (cancel_mono (mappedProductTotalCanonicalCohomologyIso F Q b' n).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    mappedProductTotalCanonicalCohomologyIso_naturality F P Q f w hw b b' n

/-- The entire isomorphism equals CE comparison, input transport, and inverse CE comparison. -/
theorem mappedProductTotalBoundedModelQuasiIsoCohomologyIso_eq [QuasiIso f] (n : ℤ) :
    mappedProductTotalBoundedModelQuasiIsoCohomologyIso F P Q f w hw b b' n =
      mappedProductTotalCanonicalCohomologyIso F P b n ≪≫
        F.boundedModelCanonicalCohomologyIso (Functor.boundedComplexQuasiIso f b b') n ≪≫
          (mappedProductTotalCanonicalCohomologyIso F Q b' n).symm := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using
    mappedProductTotalMap_canonical_transport F P Q f w hw b b' n

/-- The inverse cohomology map uses the inverse localized input morphism. -/
theorem mappedProductTotalBoundedModelQuasiIsoCohomologyIso_inv [QuasiIso f] (n : ℤ) :
    (mappedProductTotalBoundedModelQuasiIsoCohomologyIso F P Q f w hw b b' n).inv =
      (mappedProductTotalCanonicalCohomologyIso F Q b' n).hom ≫
        (F.boundedModelCanonicalCohomologyIso (Functor.boundedComplexQuasiIso f b b') n).inv ≫
        (mappedProductTotalCanonicalCohomologyIso F P b n).inv := by
  rw [mappedProductTotalBoundedModelQuasiIsoCohomologyIso_eq]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]

/-- The actual forward CE cohomology map and its constructed inverse make an identity round trip. -/
@[simp]
theorem mappedProductTotalBoundedModelQuasiIsoCohomology_hom_inv [QuasiIso f] (n : ℤ) :
    HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n ≫
        (mappedProductTotalBoundedModelQuasiIsoCohomologyIso F P Q f w hw b b' n).inv =
      𝟙 ((F.rightMappedTotalInt A P).homology n) :=
  (mappedProductTotalBoundedModelQuasiIsoCohomologyIso F P Q f w hw b b' n).hom_inv_id

/-- The inverse and actual forward CE cohomology map make the reverse identity round trip. -/
@[simp]
theorem mappedProductTotalBoundedModelQuasiIsoCohomology_inv_hom [QuasiIso f] (n : ℤ) :
    (mappedProductTotalBoundedModelQuasiIsoCohomologyIso F P Q f w hw b b' n).inv ≫
        HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n =
      𝟙 ((F.rightMappedTotalInt B Q).homology n) :=
  (mappedProductTotalBoundedModelQuasiIsoCohomologyIso F P Q f w hw b b' n).inv_hom_id

/-- The input CE augmentation retains its canonical coefficient unit under the transport. -/
@[reassoc]
theorem mappedProductTotalBoundedModelQuasiIsoCohomology_unit [QuasiIso f] (n : ℤ) :
    HomologicalComplex.homologyMap (P.mappedProductTotalAugmentation F) n ≫
        (mappedProductTotalBoundedModelQuasiIsoCohomologyIso F P Q f w hw b b' n).hom ≫
        (mappedProductTotalCanonicalCohomologyIso F Q b' n).hom =
      F.canonicalDerivedCoefficientCohomologyUnit A n ≫
        (F.boundedModelCanonicalCohomologyIso (Functor.boundedComplexQuasiIso f b b') n).hom := by
  rw [mappedProductTotalBoundedModelQuasiIsoCohomologyIso_hom,
    Category.assoc, mappedProductTotalCanonicalCohomologyIso_naturality
      F P Q f w hw b b' n, ← Category.assoc,
    mappedProductTotalCanonicalCohomologyIso_unit]

section Filtration

/-- The smart-truncation filtration, carried to CE cohomology by its canonical comparison. -/
def mappedProductTotalCanonicalTruncationFiltration
    (P : InjectiveCartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n p : ℤ) :
    Subobject ((F.rightMappedTotalInt A P).homology n) :=
  (Subobject.map (mappedProductTotalCanonicalCohomologyIso F P b n).inv).obj
    (F.boundedModelCanonicalFiltration (Functor.boundedComplexDerivedPlus A b) n p)

/-- The certified quasi-isomorphism carries each transported truncation-filtration subobject
to the corresponding target subobject. -/
theorem mappedProductTotalCanonicalTruncationFiltration_map_eq [QuasiIso f] (n p : ℤ) :
    (Subobject.map (mappedProductTotalBoundedModelQuasiIsoCohomologyIso
        F P Q f w hw b b' n).hom).obj
        (mappedProductTotalCanonicalTruncationFiltration F P b n p) =
      mappedProductTotalCanonicalTruncationFiltration F Q b' n p := by
  let e := Functor.boundedComplexQuasiIso f b b'
  have hm : (mappedProductTotalCanonicalCohomologyIso F P b n).inv ≫
      (mappedProductTotalBoundedModelQuasiIsoCohomologyIso F P Q f w hw b b' n).hom =
      (F.boundedModelCanonicalCohomologyIso e n).hom ≫
        (mappedProductTotalCanonicalCohomologyIso F Q b' n).inv := by
    rw [mappedProductTotalBoundedModelQuasiIsoCohomologyIso_eq]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  dsimp only [mappedProductTotalCanonicalTruncationFiltration]
  rw [← Subobject.map_comp, hm, Subobject.map_comp,
    F.boundedModelCanonicalFiltration_map_eq]

/-- Its filtration map is tied to the actual canonical page isomorphism through the graded chart. -/
@[reassoc]
theorem mappedProductTotalCanonicalPage_transport [QuasiIso f]
    (a : ℤ)
    [(Functor.boundedComplexDerivedPlus A b).IsGE a]
    [(Functor.boundedComplexDerivedPlus B b').IsGE a]
    (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)
    (hleft : q - r + 2 ≤ a) (hright : p < r) :
    (F.boundedModelPageComponentIso (Functor.boundedComplexQuasiIso f b b') r hr p q).hom ≫
        (F.rightDerivedFunctorPlusPageGradedIso (Functor.boundedComplexDerivedPlus B b')
          a r hr p q hleft hright).hom =
      (F.rightDerivedFunctorPlusPageGradedIso (Functor.boundedComplexDerivedPlus A b)
        a r hr p q hleft hright).hom ≫
        (F.boundedModelGradedIso (Functor.boundedComplexQuasiIso f b b') (p + q) p).hom :=
  F.boundedModelPageIso_graded (Functor.boundedComplexQuasiIso f b b')
    a r hr p q hleft hright

end Filtration

end CochainComplex.InjectiveCartanEilenbergResolutionInt
