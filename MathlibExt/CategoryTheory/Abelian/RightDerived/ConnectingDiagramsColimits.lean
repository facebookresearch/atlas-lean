/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ConnectingDiagramsPostcomposition
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape

/-!
# Colimits of objectwise derived connecting diagrams

The colimit functor acts on the actual connecting natural transformation of a
short exact diagram. An exact target preserving the specified J-colimits gives
the canonical comparison between its image and the colimit of the composite
derived connecting diagram. Its endpoint injection laws prove target-beta
naturality with the original derived coefficient maps.

If colimits of shape J are exact in the source, the same short exact diagram
has a genuine short exact colimit cocone. Native connecting naturality gives a
canonical morphism from the colimit of the objectwise derived connecting arrows
to the connecting arrow of this colimit sequence. This morphism is not asserted
to be invertible: no right-derived-colimit exchange is used.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uJ vJ uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex.ShortExactSequences

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

private theorem colimit_additive : (colim : (J ⥤ C) ⥤ C).Additive :=
  preservesFiniteColimits_le_additiveFunctor (J ⥤ C) C
    (colim : (J ⥤ C) ⥤ C) (by
      change PreservesFiniteColimits (colim : (J ⥤ C) ⥤ C)
      infer_instance)

/-- The native pointwise colimit of an actual short exact diagram is short
exact under the genuine exact-J-colimits hypothesis. -/
def colimitSequence (S : J ⥤ ShortExactSequences C) : ShortExactSequences C := by
  letI : (colim : (J ⥤ C) ⥤ C).Additive := by exact colimit_additive
  refine ⟨(ShortComplex.colimitCocone (S ⋙ (ShortComplex.isShortExact C).ι)).pt, ?_⟩
  change ((diagramFunctor.obj S).obj.map (colim : (J ⥤ C) ⥤ C)).ShortExact
  exact (diagramFunctor.obj S).property.map_of_exact (colim : (J ⥤ C) ⥤ C)

/-- The original three native colimit injections are maps of short exact sequences. -/
def colimitSequenceCocone (S : J ⥤ ShortExactSequences C) : Cocone S where
  pt := colimitSequence S
  ι :=
    { app := fun j => ObjectProperty.homMk
        (ShortComplex.colimitCocone (S ⋙ (ShortComplex.isShortExact C).ι)).ι.app j
      naturality := fun j j' f => by
        apply ObjectProperty.hom_ext
        exact (ShortComplex.colimitCocone (S ⋙ (ShortComplex.isShortExact C).ι)).ι.naturality f }

/-- The short exact cocone retains the native colimit universal property,
without assuming a chosen colimit of the short-exact-sequence category. -/
def isColimitColimitSequenceCocone (S : J ⥤ ShortExactSequences C) :
    IsColimit (colimitSequenceCocone S) where
  desc c := ObjectProperty.homMk
    ((ShortComplex.isColimitColimitCocone _).desc ((ShortComplex.isShortExact C).ι.mapCocone c))
  fac c j := by
    apply ObjectProperty.hom_ext
    exact (ShortComplex.isColimitColimitCocone _).fac
      ((ShortComplex.isShortExact C).ι.mapCocone c) j
  uniq c m hm := by
    apply ObjectProperty.hom_ext
    exact (ShortComplex.isColimitColimitCocone _).uniq
      ((ShortComplex.isShortExact C).ι.mapCocone c) m.hom
      (fun j => by simpa using congrArg (fun f => f.hom) (hm j))

end CategoryTheory.ShortComplex.ShortExactSequences

namespace CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasColimitsOfShape J D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasColimitsOfShape J E]

local notation "P₃" => (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₃
local notation "P₁" => (ShortComplex.isShortExact C).ι ⋙ ShortComplex.π₁

/-- The native colimit of the endpoint connecting diagram; its map is the
colimit functor applied to the same objectwise connecting transformation. -/
def rightDerivedConnectingColimitArrow (F : C ⥤ D) [F.Additive] (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) : Arrow D :=
  Arrow.mk (colim.map (whiskerLeft S (Functor.rightDerivedConnecting F q)))

section ExactTarget

variable (F : C ⥤ D) [F.Additive] (G H : D ⥤ E) [G.Additive] [H.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesColimitsOfShape J G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] [PreservesColimitsOfShape J H]

/-- The actual derived endpoint comparison followed by the inverse native
colimit-preservation Iso. The preservation hypothesis concerns G and J only. -/
def rightDerivedConnectingColimitEndpointIso
    (P : ShortComplex.ShortExactSequences C ⥤ C) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    colimit (S ⋙ P ⋙ (F ⋙ G).rightDerived q) ≅
      G.obj (colimit (S ⋙ P ⋙ F.rightDerived q)) :=
  colim.mapIso (isoWhiskerLeft (S ⋙ P) (F.rightDerivedCompIso G q)) ≪≫
    (preservesColimitIso G (S ⋙ P ⋙ F.rightDerived q)).symm

/-- Every original colimit injection has its canonical ordinary derived readout. -/
@[reassoc]
theorem rightDerivedConnectingColimitEndpointIso_ι
    (P : ShortComplex.ShortExactSequences C ⥤ C) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) (j : J) :
    colimit.ι (S ⋙ P ⋙ (F ⋙ G).rightDerived q) j ≫
        (rightDerivedConnectingColimitEndpointIso F G P q S).hom =
      (F.rightDerivedCompIso G q).hom.app (P.obj (S.obj j)) ≫
        G.map (colimit.ι (S ⋙ P ⋙ F.rightDerived q) j) := by
  change colimit.ι _ j ≫ (colim.map _ ≫ (preservesColimitIso G _).inv) = _
  rw [← Category.assoc, colimit.ι_map, Category.assoc, ι_preservesColimitIso_inv]

/-- The endpoint comparison commutes with the actual derived coefficient
map of an arbitrary transformation between exact J-colimit-preserving targets. -/
@[reassoc]
theorem rightDerivedConnectingColimitEndpointIso_target_naturality
    (β : G ⟶ H) (P : ShortComplex.ShortExactSequences C ⥤ C) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    colim.map (whiskerLeft (S ⋙ P) (NatTrans.rightDerived (whiskerLeft F β) q)) ≫
        (rightDerivedConnectingColimitEndpointIso F H P q S).hom =
      (rightDerivedConnectingColimitEndpointIso F G P q S).hom ≫
        β.app (colimit (S ⋙ P ⋙ F.rightDerived q)) := by
  apply colimit.hom_ext
  intro j
  calc
    _ = (NatTrans.rightDerived (whiskerLeft F β) q).app (P.obj (S.obj j)) ≫
        (F.rightDerivedCompIso H q).hom.app (P.obj (S.obj j)) ≫
        H.map (colimit.ι (S ⋙ P ⋙ F.rightDerived q) j) := by
      rw [← Category.assoc, colimit.ι_map, Category.assoc,
        rightDerivedConnectingColimitEndpointIso_ι, ← Category.assoc]
    _ = (F.rightDerivedCompIso G q).hom.app (P.obj (S.obj j)) ≫
        G.map (colimit.ι (S ⋙ P ⋙ F.rightDerived q) j) ≫
        β.app (colimit (S ⋙ P ⋙ F.rightDerived q)) := by
      rw [← Category.assoc, rightDerivedCompIso_hom_naturality_target_app,
        Category.assoc, ← β.naturality (colimit.ι (S ⋙ P ⋙ F.rightDerived q) j),
        ← Category.assoc]
    _ = _ := by rw [← rightDerivedConnectingColimitEndpointIso_ι, Category.assoc]

/-- The same original connecting square induces the canonical Iso of the
two endpoint colimit arrows. No preservation of colimits by right derivation is used. -/
def rightDerivedConnectingColimitIso (q : ℕ) (S : J ⥤ ShortComplex.ShortExactSequences C) :
    rightDerivedConnectingColimitArrow (F ⋙ G) q S ≅
      G.mapArrow.obj (rightDerivedConnectingColimitArrow F q S) :=
  Arrow.isoMk (rightDerivedConnectingColimitEndpointIso F G P₃ q S)
    (rightDerivedConnectingColimitEndpointIso F G P₁ (q + 1) S) (by
      apply colimit.hom_ext
      intro j
      calc
        _ = (F.rightDerivedCompIso G q).hom.app (S.obj j).obj.X₃ ≫
            G.map ((Functor.rightDerivedConnecting F q).app (S.obj j)) ≫
            G.map (colimit.ι (S ⋙ P₁ ⋙ F.rightDerived (q + 1)) j) := by
          rw [← Category.assoc, rightDerivedConnectingColimitEndpointIso_ι,
            Category.assoc, ← G.map_comp, colimit.ι_map, G.map_comp, ← Category.assoc]
        _ = (Functor.rightDerivedConnecting (F ⋙ G) q).app (S.obj j) ≫
            (F.rightDerivedCompIso G (q + 1)).hom.app (S.obj j).obj.X₁ ≫
            G.map (colimit.ι (S ⋙ P₁ ⋙ F.rightDerived (q + 1)) j) := by
          rw [rightDerivedCompIso_hom_connecting_app_assoc]
        _ = _ := by
          rw [Category.assoc, ← rightDerivedConnectingColimitEndpointIso_ι,
            ← Category.assoc, ← colimit.ι_map
              (whiskerLeft S (Functor.rightDerivedConnecting (F ⋙ G) q)) j, Category.assoc])

/-- The target-beta map is transported through the actual colimit-arrow Isos;
its source endpoint reader below is the native derived coefficient colimit map. -/
def rightDerivedConnectingColimitTargetMap (β : G ⟶ H) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    rightDerivedConnectingColimitArrow (F ⋙ G) q S ⟶
      rightDerivedConnectingColimitArrow (F ⋙ H) q S :=
  ((rightDerivedConnectingColimitIso F G q S).hom ≫
    ((Functor.mapArrowFunctor D E).map β).app (rightDerivedConnectingColimitArrow F q S)) ≫
    (rightDerivedConnectingColimitIso F H q S).inv

/-- Both target-map endpoints are the colimits of the same original derived
coefficient maps at q and q+1. -/
theorem rightDerivedConnectingColimitTargetMap_endpoints (β : G ⟶ H) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    (rightDerivedConnectingColimitTargetMap F G H β q S).left =
        colim.map (whiskerLeft (S ⋙ P₃) (NatTrans.rightDerived (whiskerLeft F β) q)) ∧
      (rightDerivedConnectingColimitTargetMap F G H β q S).right =
        colim.map (whiskerLeft (S ⋙ P₁)
          (NatTrans.rightDerived (whiskerLeft F β) (q + 1))) := by
  constructor
  · change ((rightDerivedConnectingColimitEndpointIso F G P₃ q S).hom ≫ _) ≫
      (rightDerivedConnectingColimitEndpointIso F H P₃ q S).inv = _
    rw [← rightDerivedConnectingColimitEndpointIso_target_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · change ((rightDerivedConnectingColimitEndpointIso F G P₁ (q + 1) S).hom ≫ _) ≫
      (rightDerivedConnectingColimitEndpointIso F H P₁ (q + 1) S).inv = _
    rw [← rightDerivedConnectingColimitEndpointIso_target_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The same derived target map commutes with the canonical colimit-arrow comparison. -/
@[reassoc]
theorem rightDerivedConnectingColimitIso_target_naturality (β : G ⟶ H) (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    rightDerivedConnectingColimitTargetMap F G H β q S ≫
        (rightDerivedConnectingColimitIso F H q S).hom =
      (rightDerivedConnectingColimitIso F G q S).hom ≫
        ((Functor.mapArrowFunctor D E).map β).app (rightDerivedConnectingColimitArrow F q S) := by
  change ((_ ≫ _) ≫ (rightDerivedConnectingColimitIso F H q S).inv) ≫
      (rightDerivedConnectingColimitIso F H q S).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ExactTarget

section SourceColimit

variable [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
  (F : C ⥤ D) [F.Additive]

/-- Native connecting naturality produces a canonical comparison morphism
to the connecting arrow of the genuine short exact input colimit.
No invertibility or derived-colimit exchange is asserted. -/
def rightDerivedConnectingColimitToInput (q : ℕ)
    (S : J ⥤ ShortComplex.ShortExactSequences C) :
    rightDerivedConnectingColimitArrow F q S ⟶
      (rightDerivedConnectingArrowFunctor F q).obj
        (ShortComplex.ShortExactSequences.colimitSequence S) :=
  Arrow.homMk
    (colimit.desc _ ((P₃ ⋙ F.rightDerived q).mapCocone
      (ShortComplex.ShortExactSequences.colimitSequenceCocone S)))
    (colimit.desc _ ((P₁ ⋙ F.rightDerived (q + 1)).mapCocone
      (ShortComplex.ShortExactSequences.colimitSequenceCocone S))) (by
        apply colimit.hom_ext
        intro j
        rw [← Category.assoc, colimit.ι_desc, ← Category.assoc,
          colimit.ι_map, Category.assoc, colimit.ι_desc]
        exact (Functor.rightDerivedConnecting F q).naturality
          ((ShortComplex.ShortExactSequences.colimitSequenceCocone S).ι.app j))

end SourceColimit

end CategoryTheory.Functor
