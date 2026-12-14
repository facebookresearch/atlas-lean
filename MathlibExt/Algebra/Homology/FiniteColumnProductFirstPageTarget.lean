/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplexTargetUnop
public import MathlibExt.Algebra.Homology.IntegerVerticalSignTwistTarget
public import MathlibExt.Algebra.Homology.SpectralSequence.Functor

/-!
# Physical first-page and successor comparisons under exact target transport

The adjacent-tail quotient comparisons give actual first-page object
isomorphisms. Restriction homology and the native unop comparison identify
their complete row terms. The canonical integer sign phase then gives the
signed-row chain comparison. Its differential square proves that the actual
physical first-page object maps form a cochain isomorphism.

The native `(1,2)` successor isomorphisms construct the second-page comparison
from that first-page cochain isomorphism. All original sum degrees and quotient
maps are retained. The input is finite support of the mapped resolution
columns, not a supplied page comparison or convergence result.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary
open HomologicalComplex₂.ResolutionProductTailCoefficient

universe uD vD uE vE uB vB

namespace HomologicalComplex₂

private def firstPagePhasePrefix {B : Type uB} [Category.{vB} B] [Abelian B]
    (K : HomologicalComplex₂ Bᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)] (p q : ℤ) :
    (K.dualResolutionTailSpectralSequence.page 1).X (p, q) ⟶
      (K.flip.X p).unop.homology (p + q - p) :=
  (finiteStageFirstLayerIso K p q).hom ≫
    homologyMap (quotientTranslatedIso K p).hom (p + q) ≫
      (K.dualResolutionTranslatedRowHomologyIso p (p + q)).hom

private def firstPagePhaseIndex {B : Type uB} [Category.{vB} B] [Abelian B]
    (K : HomologicalComplex₂ Bᵒᵖ (.down ℤ) (.down ℤ)) (p q : ℤ) :
    (K.flip.X p).unop.homology (p + q - p) ≅ (K.flip.X p).unop.homology q :=
  eqToIso (congrArg (K.flip.X p).unop.homology (show p + q - p = q by omega))

private theorem firstPageTerm_translated {B : Type uB} [Category.{vB} B] [Abelian B]
    (K : HomologicalComplex₂ Bᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)] (p q : ℤ) :
    (K.dualResolutionTailE1TermIso p q).hom = firstPagePhasePrefix K p q ≫
      (firstPagePhaseIndex K p q).hom ≫ (K.dualResolutionRowHomologyTermIso p q).hom := by
  rw [firstPageTermIso_eq]
  simp only [firstPagePhasePrefix, firstPagePhaseIndex, quotientTranslatedIso,
    dualResolutionLayerRowHomologyAtDegreeIso, Iso.trans_hom, Functor.mapIso_hom,
    homologyMap_comp, Category.assoc]

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

local notation "KH" => H.op.mapBicomplexInt K
local notation "HC" => H.mapHomologicalComplex (.up ℤ)
local notation "R" B q => (B.flip.verticalHomologyComplexOfShapes q).unop

/-- The actual unop row-complex comparison gives the signed-row
comparison through the original canonical phase isomorphisms. -/
def signedHorizontalTargetIso (q : ℤ) :
    HC.obj ((R K q).verticalIntegerSignTwist q) ≅ (R KH q).verticalIntegerSignTwist q :=
  CochainComplex.mapVerticalIntegerSignTwistIso (R K q) H q ≪≫
    (HC.obj (R K q)).verticalIntegerSignTwistIso q ≪≫
      mapUnopHorizontalHomologyIso K H q ≪≫ ((R KH q).verticalIntegerSignTwistIso q).symm

/-- The two equal integer phases cancel, retaining the original target row component. -/
@[simp]
theorem signedHorizontalTargetIso_hom_f (q p : ℤ) :
    (signedHorizontalTargetIso K H q).hom.f p = (mapUnopHorizontalHomologyIso K H q).hom.f p := by
  simp only [signedHorizontalTargetIso, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.comp_f, CochainComplex.mapVerticalIntegerSignTwistIso_hom_f]
  change (𝟙 _) ≫ ((p * q).negOnePow • 𝟙 _) ≫
      (mapUnopHorizontalHomologyIso K H q).hom.f p ≫ ((p * q).negOnePow • 𝟙 _) = _
  rw [Category.id_comp, Linear.units_smul_comp, Linear.comp_units_smul,
    Category.id_comp, Category.comp_id, smul_smul, Int.units_mul_self, one_smul]

/-- The signed comparison preserves the same canonical cochain untwisting map. -/
@[reassoc]
theorem signedHorizontalTargetIso_untwist (q : ℤ) :
    (signedHorizontalTargetIso K H q).hom ≫ ((R KH q).verticalIntegerSignTwistIso q).hom =
      HC.map ((R K q).verticalIntegerSignTwistIso q).hom ≫
        (mapUnopHorizontalHomologyIso K H q).hom := by
  simp only [signedHorizontalTargetIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [CochainComplex.mapVerticalIntegerSignTwistIso_untwist, Category.assoc]

/-- Exact target transport of the actual horizontal-homology row uses
the native preserved-homology comparison and its earned unop row isomorphism. -/
def horizontalRowHomologyTargetIso (q p : ℤ) :
    H.obj ((R K q).homology p) ≅ (R KH q).homology p :=
  (((R K q).sc p).mapHomologyIso H).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℤ) p).mapIso
      (mapUnopHorizontalHomologyIso K H q)

/-- The same native comparison transports cohomology of the actual signed row. -/
def signedHorizontalRowHomologyTargetIso (q p : ℤ) :
    H.obj (((R K q).verticalIntegerSignTwist q).homology p) ≅
      ((R KH q).verticalIntegerSignTwist q).homology p :=
  ((((R K q).verticalIntegerSignTwist q).sc p).mapHomologyIso H).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℤ) p).mapIso (signedHorizontalTargetIso K H q)

/-- The actual row-complex target comparison preserves the canonical
integer sign-untwisting map on cohomology in every original degree. -/
@[reassoc]
theorem signedHorizontalRowHomologyTargetIso_untwist (q p : ℤ) :
    (signedHorizontalRowHomologyTargetIso K H q p).hom ≫
        ((R KH q).verticalIntegerSignTwistHomologyIso q p).hom =
      H.map ((R K q).verticalIntegerSignTwistHomologyIso q p).hom ≫
        (horizontalRowHomologyTargetIso K H q p).hom := by
  have hc : homologyMap ((R KH q).verticalIntegerSignTwistIso q).inv p ≫
      homologyMap ((R KH q).verticalIntegerSignTwistIso q).hom p = 𝟙 _ := by
    rw [← homologyMap_comp, Iso.inv_hom_id, homologyMap_id]
  calc
    _ = (CochainComplex.mapVerticalIntegerSignTwistHomologyIso (R K q) H q p).hom ≫
        ((HC.obj (R K q)).verticalIntegerSignTwistHomologyIso q p).hom ≫
          homologyMap (mapUnopHorizontalHomologyIso K H q).hom p := by
      simp only [signedHorizontalRowHomologyTargetIso, signedHorizontalTargetIso,
        CochainComplex.mapVerticalIntegerSignTwistHomologyIso,
        CochainComplex.verticalIntegerSignTwistHomologyIso, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_hom, homologyMap_comp, Category.assoc]
      rw [hc, Category.comp_id]
    _ = _ := by
      rw [CochainComplex.mapVerticalIntegerSignTwistHomologyIso_untwist_assoc]
      simp only [horizontalRowHomologyTargetIso, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_hom, Category.assoc]

@[reassoc]
private theorem horizontalHomologyIndexTarget (p i j : ℤ) (h : i = j) :
    H.map (eqToIso (congrArg (K.flip.X p).unop.homology h)).hom ≫
        (mapHorizontalRowHomologyIso K H p j).hom =
      (mapHorizontalRowHomologyIso K H p i).hom ≫
        (eqToIso (congrArg (KH.flip.X p).unop.homology h)).hom := by
  subst j
  simp only [eqToIso_refl, Iso.refl_hom, Functor.map_id, Category.id_comp, Category.comp_id]

variable [K.HasTotal (.down ℤ)]
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r))

local instance : KH.HasTotal (.down ℤ) := hasTotal_map_of_finiteColumns K H hz b hupper

/-- The physical adjacent-quotient object comparison preserves the complete
native signed first-page term, including restriction and homology-unop. -/
@[reassoc]
theorem finiteColumnFirstPageTargetIso_term (p q : ℤ) :
    H.map (K.dualResolutionTailE1TermIso p q).hom ≫ (signedHorizontalTargetIso K H q).hom.f p =
      (finiteColumnFirstPageLayerTargetIso K H hz b hupper p q).hom ≫
        (KH.dualResolutionTailE1TermIso p q).hom := by
  have hrow := mapUnopHorizontalHomologyIso_row K H q p
  change H.map (K.dualResolutionRowHomologyTermIso p q).hom ≫
      (mapUnopHorizontalHomologyIso K H q).hom.f p =
    (mapHorizontalRowHomologyIso K H p q).hom ≫
      (KH.dualResolutionRowHomologyTermIso p q).hom at hrow
  calc
    _ = H.map (firstPagePhasePrefix K p q) ≫ H.map (firstPagePhaseIndex K p q).hom ≫
        H.map (K.dualResolutionRowHomologyTermIso p q).hom ≫
          (mapUnopHorizontalHomologyIso K H q).hom.f p := by
      rw [firstPageTerm_translated K p q, signedHorizontalTargetIso_hom_f]
      simp only [Functor.map_comp, Category.assoc]
    _ = H.map (firstPagePhasePrefix K p q) ≫ H.map (firstPagePhaseIndex K p q).hom ≫
        (mapHorizontalRowHomologyIso K H p q).hom ≫
          (KH.dualResolutionRowHomologyTermIso p q).hom := by rw [hrow]
    _ = H.map (firstPagePhasePrefix K p q) ≫
        (mapHorizontalRowHomologyIso K H p (p + q - p)).hom ≫
          (firstPagePhaseIndex KH p q).hom ≫
            (KH.dualResolutionRowHomologyTermIso p q).hom := by
      rw [horizontalHomologyIndexTarget_assoc K H p (p + q - p) q (by omega)]
    _ = (finiteColumnFirstPageLayerTargetIso K H hz b hupper p q).hom ≫
        firstPagePhasePrefix KH p q ≫ (firstPagePhaseIndex KH p q).hom ≫
          (KH.dualResolutionRowHomologyTermIso p q).hom := by
      simpa only [firstPagePhasePrefix, Category.assoc] using
        congrArg (fun f => f ≫ (firstPagePhaseIndex KH p q).hom ≫
          (KH.dualResolutionRowHomologyTermIso p q).hom)
          (finiteColumnFirstPageLayerTargetIso_row_prefix K H hz b hupper p q)
    _ = _ := by rw [firstPageTerm_translated KH p q]; simp only [Category.assoc]

/-- The actual physical first-page object comparison commutes with the
native first differential, through the established signed-row equations. -/
@[reassoc]
theorem finiteColumnFirstPageTargetIso_d (p q : ℤ) :
    (finiteColumnFirstPageLayerTargetIso K H hz b hupper p q).hom ≫
        (KH.dualResolutionTailSpectralSequence.page 1).d (p, q) (p + 1, q) =
      H.map ((K.dualResolutionTailSpectralSequence.page 1).d (p, q) (p + 1, q)) ≫
        (finiteColumnFirstPageLayerTargetIso K H hz b hupper (p + 1) q).hom := by
  apply (cancel_mono (KH.dualResolutionTailE1TermIso (p + 1) q).hom).1
  simp only [Category.assoc]
  rw [KH.dualResolutionTailE1TermIso_d,
    ← finiteColumnFirstPageTargetIso_term_assoc K H hz b hupper p q]
  rw [(signedHorizontalTargetIso K H q).hom.comm p (p + 1)]
  change H.map (K.dualResolutionTailE1TermIso p q).hom ≫
      H.map ((K.dualResolutionSignedHorizontalHomologyComplex q).d p (p + 1)) ≫
        (signedHorizontalTargetIso K H q).hom.f (p + 1) = _
  rw [← Category.assoc, ← Functor.map_comp, ← K.dualResolutionTailE1TermIso_d,
    Functor.map_comp, Category.assoc,
    finiteColumnFirstPageTargetIso_term K H hz b hupper (p + 1) q]

/-- The constructed physical object maps, with their proved differential
square, form an isomorphism of the actual first-page complexes. -/
def finiteColumnFirstPageTargetIso :
    (H.mapHomologicalComplex (ComplexShape.up' ((1, 0) : ℤ × ℤ))).obj
        (K.dualResolutionTailSpectralSequence.page 1) ≅
      KH.dualResolutionTailSpectralSequence.page 1 := by
  exact HomologicalComplex.Hom.isoOfComponents
    (fun pq => finiteColumnFirstPageLayerTargetIso K H hz b hupper pq.1 pq.2)
    (fun i j hij => by
      rcases i with ⟨p, q⟩
      rcases j with ⟨p', q'⟩
      change (p, q) + (1, 0) = (p', q') at hij
      have hp : p' = p + 1 := by simpa using (congrArg Prod.fst hij).symm
      have hq : q' = q := by simpa using (congrArg Prod.snd hij).symm
      subst p' q'
      exact finiteColumnFirstPageTargetIso_d K H hz b hupper p q)

/-- The first-page isomorphism retains each original adjacent-quotient comparison. -/
@[simp]
theorem finiteColumnFirstPageTargetIso_hom_f (p q : ℤ) :
    (finiteColumnFirstPageTargetIso K H hz b hupper).hom.f (p, q) =
      (finiteColumnFirstPageLayerTargetIso K H hz b hupper p q).hom := rfl

/-- The actual native successor isomorphisms construct the second-page
comparison from the proved first-page cochain comparison. -/
def finiteColumnSecondPageTargetIso (pq : ℤ × ℤ) :
    H.obj ((K.dualResolutionTailSpectralSequence.page 2).X pq) ≅
      (KH.dualResolutionTailSpectralSequence.page 2).X pq :=
  ((H.mapSpectralSequence K.dualResolutionTailSpectralSequence).iso 1 2 pq rfl le_rfl).symm ≪≫
    (HomologicalComplex.homologyFunctor E (ComplexShape.up' ((1, 0) : ℤ × ℤ)) pq).mapIso
      (finiteColumnFirstPageTargetIso K H hz b hupper) ≪≫
        KH.dualResolutionTailSpectralSequence.iso 1 2 pq rfl le_rfl

/-- The second-page comparison satisfies the genuine native successor
square with the same first-page complex map and no comparison premise. -/
@[reassoc]
theorem finiteColumnSecondPageTargetIso_successor (pq : ℤ × ℤ) :
    ((H.mapSpectralSequence K.dualResolutionTailSpectralSequence).iso 1 2 pq rfl le_rfl).hom ≫
        (finiteColumnSecondPageTargetIso K H hz b hupper pq).hom =
      homologyMap (finiteColumnFirstPageTargetIso K H hz b hupper).hom pq ≫
        (KH.dualResolutionTailSpectralSequence.iso 1 2 pq rfl le_rfl).hom := by
  simp only [finiteColumnSecondPageTargetIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]

end HomologicalComplex₂
