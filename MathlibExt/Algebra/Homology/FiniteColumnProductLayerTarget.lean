/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FiniteColumnProductTailPostcomposition
public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientPhase
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact target compatibility of the physical first-page presentation

The actual adjacent-tail quotient is compared through native cokernel
preservation and the original product-tail comparison. Its original diagonal
projection agrees with the translated horizontal-row comparison under the
target functor. The induced homology square retains the native first-page
physical presentation at its original total degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCommonBoundary
open HomologicalComplex₂.ResolutionProductTailCoefficient

universe uD vD uE vE

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  (H : D ⥤ E) [H.Additive]

local notation "KH" => H.op.mapBicomplexInt K
local notation "T" B p => ((B.flip.X p).restriction
  (ComplexShape.integerDownTranslateEmbedding p)).unop
local notation "HC" => H.mapHomologicalComplex (.up ℤ)

/-- The target functor maps the original translated row by identity component charts. -/
def mapTranslatedHorizontalRowIso (p : ℤ) : HC.obj (T K p) ≅ T KH p :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    (fun i j hij => by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

@[simp]
theorem mapTranslatedHorizontalRowIso_hom_f (p n : ℤ) :
    (mapTranslatedHorizontalRowIso K H p).hom.f n = 𝟙 ((T KH p).X n) := rfl

variable [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Exact target transport identifies the cohomology of the same translated original row. -/
def mapTranslatedHorizontalRowHomologyIso (p n : ℤ) :
    H.obj ((T K p).homology n) ≅ (T KH p).homology n :=
  (((T K p).sc n).mapHomologyIso H).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℤ) n).mapIso
      (mapTranslatedHorizontalRowIso K H p)

variable [K.HasTotal (.down ℤ)]
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r))

local instance : KH.HasTotal (.down ℤ) := hasTotal_map_of_finiteColumns K H hz b hupper

/-- Native cokernel preservation compares the actual adjacent-tail quotients. -/
def finiteColumnLayerTargetIso (p : ℤ) : HC.obj (layer K p) ≅ layer KH p :=
  PreservesCokernel.iso HC (K.dualResolutionTailMap p (p + 1) (by omega)) ≪≫
    cokernel.mapIso (HC.map (K.dualResolutionTailMap p (p + 1) (by omega)))
      (KH.dualResolutionTailMap p (p + 1) (by omega))
      (finiteColumnProductTailIso K H hz b hupper (p + 1))
      (finiteColumnProductTailIso K H hz b hupper p)
        (finiteColumnProductTailIso_cut K H hz b hupper p (p + 1) (by omega))

/-- The layer comparison retains the original cokernel projection of the actual tail map. -/
@[reassoc]
theorem finiteColumnLayerTargetIso_π (p : ℤ) :
    HC.map (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) ≫
        (finiteColumnLayerTargetIso K H hz b hupper p).hom =
      (finiteColumnProductTailIso K H hz b hupper p).hom ≫
        cokernel.π (KH.dualResolutionTailMap p (p + 1) (by omega)) := by
  change HC.map (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) ≫
    ((PreservesCokernel.iso HC (K.dualResolutionTailMap p (p + 1) (by omega))).hom ≫
      cokernel.map _ _ (finiteColumnProductTailIso K H hz b hupper (p + 1)).hom
        (finiteColumnProductTailIso K H hz b hupper p).hom
          (finiteColumnProductTailIso_cut K H hz b hupper p (p + 1) (by omega))) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

/-- The published layer-to-row chart commutes with the target functor through its original projection. -/
@[reassoc]
theorem finiteColumnLayerTargetIso_translated (p : ℤ) :
    HC.map (quotientTranslatedIso K p).hom ≫ (mapTranslatedHorizontalRowIso K H p).hom =
      (finiteColumnLayerTargetIso K H hz b hupper p).hom ≫ (quotientTranslatedIso KH p).hom := by
  apply (cancel_epi (HC.map (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))))).1
  simp only [Category.assoc]
  rw [finiteColumnLayerTargetIso_π_assoc K H hz b hupper p]
  apply HomologicalComplex.hom_ext
  intro n
  change H.map ((cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))).f n) ≫
      (H.map ((quotientTranslatedIso K p).hom.f n) ≫ 𝟙 _) =
    (finiteColumnTailDegreeIso K H hz b hupper p n).hom ≫
      ((cokernel.π (KH.dualResolutionTailMap p (p + 1) (by omega))).f n ≫
        (quotientTranslatedIso KH p).hom.f n)
  rw [Category.comp_id, ← Functor.map_comp,
    quotientTranslated_projection K p n, quotientTranslated_projection KH p n]
  exact (finiteColumnTailDegreeIso_projection K H hz b hupper p (n - p) p n (by omega)).symm

/-- Exact target transport computes homology of the original physical layer. -/
def finiteColumnLayerTargetHomologyIso (p n : ℤ) :
    H.obj ((layer K p).homology n) ≅ (layer KH p).homology n :=
  (((layer K p).sc n).mapHomologyIso H).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℤ) n).mapIso
      (finiteColumnLayerTargetIso K H hz b hupper p)

/-- The exact homology comparison retains the actual layer-to-translated-row cochain map. -/
@[reassoc]
theorem finiteColumnLayerTargetHomologyIso_translated (p n : ℤ) :
    H.map (homologyMap (quotientTranslatedIso K p).hom n) ≫
        (mapTranslatedHorizontalRowHomologyIso K H p n).hom =
      (finiteColumnLayerTargetHomologyIso K H hz b hupper p n).hom ≫
        homologyMap (quotientTranslatedIso KH p).hom n := by
  have hnat : H.map (homologyMap (quotientTranslatedIso K p).hom n) ≫
        (((T K p).sc n).mapHomologyIso H).inv =
      (((layer K p).sc n).mapHomologyIso H).inv ≫
        homologyMap (HC.map (quotientTranslatedIso K p).hom) n := by
    simpa only [HomologicalComplex.homologyMap] using
      CategoryTheory.ShortComplex.mapHomologyIso_inv_naturality
        ((HomologicalComplex.shortComplexFunctor D (.up ℤ) n).map (quotientTranslatedIso K p).hom) H
  simp only [mapTranslatedHorizontalRowHomologyIso, finiteColumnLayerTargetHomologyIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, hnat, Category.assoc, ← homologyMap_comp,
    finiteColumnLayerTargetIso_translated K H hz b hupper p, homologyMap_comp]

/-- The native first-page physical presentation is compared through the actual layer homology. -/
def finiteColumnFirstPageLayerTargetIso (p q : ℤ) :
    H.obj ((K.dualResolutionTailSpectralSequence.page 1).X (p, q)) ≅
      (KH.dualResolutionTailSpectralSequence.page 1).X (p, q) :=
  H.mapIso (finiteStageFirstLayerIso K p q) ≪≫
    finiteColumnLayerTargetHomologyIso K H hz b hupper p (p + q) ≪≫
      (finiteStageFirstLayerIso KH p q).symm

/-- The translated-row prefix of the published phase chart is preserved at the original sum degree. -/
@[reassoc]
theorem finiteColumnFirstPageLayerTargetIso_phase_prefix (p q : ℤ) :
    H.map ((finiteStageFirstLayerIso K p q).hom ≫
        homologyMap (quotientTranslatedIso K p).hom (p + q)) ≫
          (mapTranslatedHorizontalRowHomologyIso K H p (p + q)).hom =
      (finiteColumnFirstPageLayerTargetIso K H hz b hupper p q).hom ≫
        (finiteStageFirstLayerIso KH p q).hom ≫
          homologyMap (quotientTranslatedIso KH p).hom (p + q) := by
  simp only [finiteColumnFirstPageLayerTargetIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [finiteColumnLayerTargetHomologyIso_translated K H hz b hupper p (p + q)]

end HomologicalComplex₂
