/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ConnectingDiagramsColimits
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionCoherence
public import MathlibExt.CategoryTheory.Abelian.RightDerived.PostcompositionCoefficientNaturality

/-!
# Two exact targets on colimit connecting diagrams

The canonical colimit connecting comparison for two exact targets agrees
with the two-step comparison, including its inverse and identity target.
The proof retains the original colimit injections and the actual ordinary
derived comparison-composition law. The input preservation conditions are
the same structural J-colimit preservation conditions as for each target.

Coefficient naturality of the endpoint comparison also identifies target
maps whiskered in either exact factor. Every arrow is the original colimit
connecting map; no right-derived-colimit exchange, target faithfulness,
or chosen comparison equality is supplied as an input.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD uE vE uA vA

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasColimitsOfShape J D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasColimitsOfShape J E]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasColimitsOfShape J A]

local notation "P₃" => (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃
local notation "P₁" => (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁

/-- Endpoint colimit comparisons retain arbitrary coefficient transformations,
with the original mapped derived coefficient map on each injection. -/
@[reassoc]
theorem rightDerivedConnectingColimitEndpointIso_coefficient_naturality
    (F F' : C ⥤ D) [F.Additive] [F'.Additive] (α : F ⟶ F')
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesColimitsOfShape J G] (P : ShortComplex.ShortExactSequences C ⥤ C)
    (q : ℕ) (S : J ⥤ ShortComplex.ShortExactSequences C) :
    colim.map (whiskerLeft (S ⋙ P) (NatTrans.rightDerived (whiskerRight α G) q)) ≫
        (rightDerivedConnectingColimitEndpointIso F' G P q S).hom =
      (rightDerivedConnectingColimitEndpointIso F G P q S).hom ≫
        G.map (colim.map (whiskerLeft (S ⋙ P) (NatTrans.rightDerived α q))) := by
  apply colimit.hom_ext
  intro j
  calc
    _ = ((NatTrans.rightDerived (whiskerRight α G) q).app (P.obj (S.obj j)) ≫
        (F'.rightDerivedCompIso G q).hom.app (P.obj (S.obj j))) ≫
        G.map (colimit.ι (S ⋙ P ⋙ F'.rightDerived q) j) := by
      rw [← Category.assoc, colimit.ι_map, Category.assoc,
        rightDerivedConnectingColimitEndpointIso_ι, ← Category.assoc]
    _ = ((F.rightDerivedCompIso G q).hom.app (P.obj (S.obj j)) ≫
        G.map ((NatTrans.rightDerived α q).app (P.obj (S.obj j)))) ≫
        G.map (colimit.ι (S ⋙ P ⋙ F'.rightDerived q) j) := by
      rw [rightDerivedCompIso_hom_naturality_coefficient_app]
    _ = _ := by
      rw [Category.assoc, ← G.map_comp, ← colimit.ι_map
          (whiskerLeft (S ⋙ P) (NatTrans.rightDerived α q)) j,
        G.map_comp, ← Category.assoc, ← rightDerivedConnectingColimitEndpointIso_ι,
        Category.assoc]

section Composition

variable (F : C ⥤ D) [F.Additive]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesColimitsOfShape J G]
  (H : E ⥤ A) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesColimitsOfShape J H]

/-- The direct endpoint comparison for G then H is the same two-step map,
proved on the original colimit injections. -/
@[reassoc]
theorem rightDerivedConnectingColimitEndpointIso_comp_hom
    (P : ShortComplex.ShortExactSequences C ⥤ C) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    (rightDerivedConnectingColimitEndpointIso F (G ⋙ H) P q S).hom =
      (rightDerivedConnectingColimitEndpointIso (F ⋙ G) H P q S).hom ≫
        H.map (rightDerivedConnectingColimitEndpointIso F G P q S).hom := by
  apply colimit.hom_ext
  intro j
  calc
    _ = (((F ⋙ G).rightDerivedCompIso H q).hom.app (P.obj (S.obj j)) ≫
        H.map ((F.rightDerivedCompIso G q).hom.app (P.obj (S.obj j)))) ≫
        H.map (G.map (colimit.ι (S ⋙ P ⋙ F.rightDerived q) j)) := by
      rw [rightDerivedConnectingColimitEndpointIso_ι, rightDerivedCompIso_comp_hom_app]
    _ = _ := by
      rw [← Category.assoc, rightDerivedConnectingColimitEndpointIso_ι,
        Category.assoc, ← H.map_comp, rightDerivedConnectingColimitEndpointIso_ι,
        H.map_comp, ← Category.assoc]

/-- The full connecting-arrow Iso is coherent for two exact targets. Its
source and target endpoint equalities are the same canonical q/q+1 formulas. -/
theorem rightDerivedConnectingColimitIso_comp (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    rightDerivedConnectingColimitIso F (G ⋙ H) q S =
      rightDerivedConnectingColimitIso (F ⋙ G) H q S ≪≫
        H.mapArrow.mapIso (rightDerivedConnectingColimitIso F G q S) := by
  apply Iso.ext
  apply Arrow.hom_ext
  · exact rightDerivedConnectingColimitEndpointIso_comp_hom F G H P₃ q S
  · exact rightDerivedConnectingColimitEndpointIso_comp_hom F G H P₁ (q + 1) S

/-- The inverse comparison follows the same two exact targets in reverse order. -/
theorem rightDerivedConnectingColimitIso_comp_inv (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    (rightDerivedConnectingColimitIso F (G ⋙ H) q S).inv =
      H.mapArrow.map (rightDerivedConnectingColimitIso F G q S).inv ≫
        (rightDerivedConnectingColimitIso (F ⋙ G) H q S).inv := by
  simpa only [Iso.trans_inv, Functor.mapIso_inv] using
    congrArg (fun e => e.inv) (rightDerivedConnectingColimitIso_comp F G H q S)

end Composition

/-- The identity endpoint comparison is proved from canonical composition,
not chosen as a replacement for the original comparison. -/
theorem rightDerivedConnectingColimitEndpointIso_id (F : C ⥤ D) [F.Additive]
    (P : ShortComplex.ShortExactSequences C ⥤ C) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    (rightDerivedConnectingColimitEndpointIso F (𝟭 D) P q S).hom = 𝟙 _ := by
  have h := rightDerivedConnectingColimitEndpointIso_comp_hom F (𝟭 D) (𝟭 D) P q S
  change (rightDerivedConnectingColimitEndpointIso F (𝟭 D) P q S).hom =
    (rightDerivedConnectingColimitEndpointIso F (𝟭 D) P q S).hom ≫
      (rightDerivedConnectingColimitEndpointIso F (𝟭 D) P q S).hom at h
  apply (cancel_epi (rightDerivedConnectingColimitEndpointIso F (𝟭 D) P q S).hom).mp
  simpa only [Category.comp_id] using h.symm

/-- The original connecting-arrow comparison for the identity exact target
is the identity Iso, with its original native colimit arrow retained. -/
theorem rightDerivedConnectingColimitIso_id (F : C ⥤ D) [F.Additive] (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    rightDerivedConnectingColimitIso F (𝟭 D) q S =
      Iso.refl (rightDerivedConnectingColimitArrow F q S) := by
  apply Iso.ext
  apply Arrow.hom_ext
  · exact rightDerivedConnectingColimitEndpointIso_id F P₃ q S
  · exact rightDerivedConnectingColimitEndpointIso_id F P₁ (q + 1) S

/-- A noninvertible transformation of identity targets remains its actual
map on the original colimit connecting arrow. -/
theorem rightDerivedConnectingColimitTargetMap_id_targets
    (F : C ⥤ D) [F.Additive] (β : 𝟭 D ⟶ 𝟭 D) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    rightDerivedConnectingColimitTargetMap F (𝟭 D) (𝟭 D) β q S =
      ((Functor.mapArrowFunctor D D).map β).app (rightDerivedConnectingColimitArrow F q S) := by
  simp [rightDerivedConnectingColimitTargetMap, rightDerivedConnectingColimitIso_id]

/-- Whiskering a target map in the second exact factor retains the same
derived coefficient colimit maps on both connecting endpoints. -/
theorem rightDerivedConnectingColimitTargetMap_whiskerLeft
    (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesColimitsOfShape J G]
    (H K : E ⥤ A) [H.Additive] [K.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] [PreservesColimitsOfShape J H]
    [PreservesFiniteLimits K] [PreservesFiniteColimits K] [PreservesColimitsOfShape J K]
    (β : H ⟶ K) (q : ℕ) (S : J ⥤ ShortComplex.ShortExactSequences C) :
    rightDerivedConnectingColimitTargetMap F (G ⋙ H) (G ⋙ K) (whiskerLeft G β) q S =
      rightDerivedConnectingColimitTargetMap (F ⋙ G) H K β q S := by
  apply Arrow.hom_ext
  · rw [(rightDerivedConnectingColimitTargetMap_endpoints
      F (G ⋙ H) (G ⋙ K) (whiskerLeft G β) q S).1,
      (rightDerivedConnectingColimitTargetMap_endpoints (F ⋙ G) H K β q S).1]
  · rw [(rightDerivedConnectingColimitTargetMap_endpoints
      F (G ⋙ H) (G ⋙ K) (whiskerLeft G β) q S).2,
      (rightDerivedConnectingColimitTargetMap_endpoints (F ⋙ G) H K β q S).2]

/-- Whiskering a target map in the first exact factor is conjugated by the
same second-factor connecting comparisons, with no new connecting square input. -/
theorem rightDerivedConnectingColimitTargetMap_whiskerRight
    (F : C ⥤ D) [F.Additive]
    (G G' : D ⥤ E) [G.Additive] [G'.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesColimitsOfShape J G]
    [PreservesFiniteLimits G'] [PreservesFiniteColimits G'] [PreservesColimitsOfShape J G']
    (H : E ⥤ A) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesColimitsOfShape J H] (β : G ⟶ G') (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    rightDerivedConnectingColimitTargetMap F (G ⋙ H) (G' ⋙ H) (whiskerRight β H) q S =
      ((rightDerivedConnectingColimitIso (F ⋙ G) H q S).hom ≫
        H.mapArrow.map (rightDerivedConnectingColimitTargetMap F G G' β q S)) ≫
        (rightDerivedConnectingColimitIso (F ⋙ G') H q S).inv := by
  apply (cancel_mono (rightDerivedConnectingColimitIso (F ⋙ G') H q S).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Arrow.hom_ext
  · change _ ≫ (rightDerivedConnectingColimitEndpointIso (F ⋙ G') H P₃ q S).hom =
      (rightDerivedConnectingColimitEndpointIso (F ⋙ G) H P₃ q S).hom ≫ H.map _
    rw [(rightDerivedConnectingColimitTargetMap_endpoints
        F (G ⋙ H) (G' ⋙ H) (whiskerRight β H) q S).1,
      (rightDerivedConnectingColimitTargetMap_endpoints F G G' β q S).1]
    exact rightDerivedConnectingColimitEndpointIso_coefficient_naturality
      (F ⋙ G) (F ⋙ G') (whiskerLeft F β) H P₃ q S
  · change _ ≫ (rightDerivedConnectingColimitEndpointIso (F ⋙ G') H P₁ (q + 1) S).hom =
      (rightDerivedConnectingColimitEndpointIso (F ⋙ G) H P₁ (q + 1) S).hom ≫ H.map _
    rw [(rightDerivedConnectingColimitTargetMap_endpoints
        F (G ⋙ H) (G' ⋙ H) (whiskerRight β H) q S).2,
      (rightDerivedConnectingColimitTargetMap_endpoints F G G' β q S).2]
    exact rightDerivedConnectingColimitEndpointIso_coefficient_naturality
      (F ⋙ G) (F ⋙ G') (whiskerLeft F β) H P₁ (q + 1) S

end CategoryTheory.Functor
