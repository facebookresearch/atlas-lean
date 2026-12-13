/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.RestrictionTarget
public import MathlibExt.Algebra.Homology.FiniteColumnProductLayerTarget

/-!
# Exact target compatibility of the translated row homology chart

Restriction homology transports the translated row comparison to the original
horizontal row. Composing this square with the adjacent-layer comparison gives
the first-page row homology square at total degree `p + q`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex₂.ResolutionProductTailCoefficient

universe uD vD uE vE

namespace HomologicalComplex₂

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ))
  (H : D ⥤ E) [H.Additive]

local notation "KH" => H.op.mapBicomplexInt K
local notation "R" B p => (B.flip.X p).unop
local notation "T" B p => (B.resolutionLayerTranslatedRow p).unop
local notation "HC" => H.mapHomologicalComplex (.up ℤ)

/-- Target transport of the horizontal row has identity components. -/
def mapHorizontalRowIso (p : ℤ) : HC.obj (R K p) ≅ R KH p :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    (fun _ _ _ => by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

/-- Restricting the horizontal row comparison gives the translated row comparison. -/
theorem mapHorizontalRowIso_restriction (p : ℤ) :
    (mapRestrictionIso (R K p) H (ComplexShape.integerDownTranslateEmbedding p).op).hom ≫
        restrictionMap (mapHorizontalRowIso K H p).hom
          (ComplexShape.integerDownTranslateEmbedding p).op =
      (mapTranslatedHorizontalRowIso K H p).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change (𝟙 _) ≫ (𝟙 _) = 𝟙 _
  exact Category.id_comp _

variable [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Exact target transport identifies the homology of the original horizontal row. -/
def mapHorizontalRowHomologyIso (p n : ℤ) : H.obj ((R K p).homology n) ≅ (R KH p).homology n :=
  (((R K p).sc n).mapHomologyIso H).symm ≪≫
    (HomologicalComplex.homologyFunctor E (.up ℤ) n).mapIso (mapHorizontalRowIso K H p)

/-- The translated homology chart commutes with target transport at the original row degree. -/
@[reassoc]
theorem mapTranslatedHorizontalRowHomologyIso_restriction (p n : ℤ) :
    H.map (K.dualResolutionTranslatedRowHomologyIso p n).hom ≫
        (mapHorizontalRowHomologyIso K H p (n - p)).hom =
      (mapTranslatedHorizontalRowHomologyIso K H p n).hom ≫
        (KH.dualResolutionTranslatedRowHomologyIso p n).hom := by
  let e := (ComplexShape.integerDownTranslateEmbedding p).op
  have hr := map_restrictionHomologyIso_hom (R K p) H e
    (n - 1) n (n + 1) (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    rfl rfl rfl (by rw [CochainComplex.prev]; omega) (by rw [CochainComplex.next]; omega)
  have hn := restrictionCompare_naturality (mapHorizontalRowIso K H p).hom e
    (n - 1) n (n + 1) (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    rfl rfl rfl (by rw [CochainComplex.prev]; omega) (by rw [CochainComplex.next]; omega)
  simp only [mapHorizontalRowHomologyIso, mapTranslatedHorizontalRowHomologyIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  calc
    _ = (((T K p).sc n).mapHomologyIso H).inv ≫
        homologyMap (mapRestrictionIso (R K p) H e).hom n ≫
          (((HC.obj (R K p)).restrictionHomologyIso e (n - 1) n (n + 1)
            (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n) rfl rfl rfl
            (by rw [CochainComplex.prev]; omega) (by rw [CochainComplex.next]; omega)).hom) ≫
              homologyMap (mapHorizontalRowIso K H p).hom (n - p) := by
      simpa only [dualResolutionTranslatedRowHomologyIso, e, Category.assoc] using
        congrArg (fun f => f ≫ homologyMap (mapHorizontalRowIso K H p).hom (n - p)) hr
    _ = (((T K p).sc n).mapHomologyIso H).inv ≫
        homologyMap (mapRestrictionIso (R K p) H e).hom n ≫
          homologyMap (restrictionMap (mapHorizontalRowIso K H p).hom e) n ≫
            (KH.dualResolutionTranslatedRowHomologyIso p n).hom := by
      simpa only [dualResolutionTranslatedRowHomologyIso, e, Category.assoc] using
        congrArg (fun f => (((T K p).sc n).mapHomologyIso H).inv ≫
          homologyMap (mapRestrictionIso (R K p) H e).hom n ≫ f) hn.symm
    _ = _ := by
      have hh := congrArg (fun f => homologyMap f n)
        (mapHorizontalRowIso_restriction K H p)
      simpa only [homologyMap_comp, Category.assoc] using
        congrArg (fun f => (((T K p).sc n).mapHomologyIso H).inv ≫ f ≫
          (KH.dualResolutionTranslatedRowHomologyIso p n).hom) hh

variable [K.HasTotal (.down ℤ)]
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))
  (b : ℤ) (hupper : ∀ q r : ℤ, b ≤ r → IsZero ((K.X q).X r))

local instance : KH.HasTotal (.down ℤ) := hasTotal_map_of_finiteColumns K H hz b hupper

/-- The first-page row homology square retains the original sum degree and physical quotient map. -/
@[reassoc]
theorem finiteColumnFirstPageLayerTargetIso_row_prefix (p q : ℤ) :
    H.map ((finiteStageFirstLayerIso K p q).hom ≫
        homologyMap (quotientTranslatedIso K p).hom (p + q) ≫
          (K.dualResolutionTranslatedRowHomologyIso p (p + q)).hom) ≫
            (mapHorizontalRowHomologyIso K H p (p + q - p)).hom =
      (finiteColumnFirstPageLayerTargetIso K H hz b hupper p q).hom ≫
        (finiteStageFirstLayerIso KH p q).hom ≫
          homologyMap (quotientTranslatedIso KH p).hom (p + q) ≫
            (KH.dualResolutionTranslatedRowHomologyIso p (p + q)).hom := by
  simp only [Functor.map_comp, Category.assoc]
  rw [mapTranslatedHorizontalRowHomologyIso_restriction K H p (p + q)]
  simpa only [Functor.map_comp, Category.assoc] using
    finiteColumnFirstPageLayerTargetIso_phase_prefix_assoc K H hz b hupper p q
      (KH.dualResolutionTranslatedRowHomologyIso p (p + q)).hom

end HomologicalComplex₂
