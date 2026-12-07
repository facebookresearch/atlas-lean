/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Comparison.Basic

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The unit adjoint equivalence for bicategory strictification

For an arbitrary bicategory, the identity on its strict string bicategory is
adjoint equivalent to evaluation followed by singleton. Both strong
transformations use the empty word as their object component, and their
naturality uses the specified hom-category unit and the actual unitors.
The loop modifications retain the original right unitor and its inverse;
both internal triangles hold for these exact choices.

This is the unit-side comparison data used in Gurski, Proposition 6.1.7.
The counit-side comparison, global triangle modifications, and full biadjoint
biequivalence are separate constructions.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver
open scoped CategoryTheory.Prod

universe w v u w₀ v₀ u₀

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The identity-component compositor frame, proved here for arbitrary native
bicategory isomorphisms. No comparison or frame law is an input. -/
private theorem unitCapCompositionFrame
    {C : Type u₀} [Bicategory.{w₀, v₀} C] {X Y Z : C}
    (A A' : X ⟶ Y) (D D' : Y ⟶ Z) (ca : A ≅ A') (cd : D ≅ D') :
    (ρ_ (A ≫ D)).hom ≫ A ◁ cd.hom ≫ ca.hom ▷ D' ≫ (λ_ (A' ≫ D')).inv =
      (α_ A D (𝟙 Z)).hom ≫ A ◁ ((ρ_ D).hom ≫ cd.hom ≫ (λ_ D').inv) ≫
        (α_ A (𝟙 Y) D').inv ≫ ((ρ_ A).hom ≫ ca.hom ≫ (λ_ A').inv) ▷ D' ≫
        (α_ (𝟙 X) A' D').hom := by
  bicategory

/-- The chosen hom-unit framed by the actual string right and left unitors. -/
private def unitNaturality (a b : B) (p : HomCategory a b) :
    @Iso (HomCategory a b) (inferInstance : Category.{w} (HomCategory a b))
      (p.comp (Path.nil : HomCategory b b))
      ((Path.nil : HomCategory a a).comp
        ((singletonFunctor a b).obj (pathEval p))) :=
  (concatRightUnitorNatIso a b).app p ≪≫ (unitIso a b).app p ≪≫
    ((concatLeftUnitorNatIso a b).app
      ((singletonFunctor a b).obj (pathEval p))).symm

/-- The raw concatenation square for the actual specified unit and both caps. -/
private theorem unitCap_comp (a b c : B)
    (p : HomCategory a b) (q : HomCategory b c) :
    ((unitIso a c).app (p.comp q)).hom ≫
        (singletonFunctor a c).map (pathEvalConcatIso p q).hom ≫
        (singletonMapComp (pathEval p) (pathEval q)).hom =
      (concatFunctor a b c).map
        (((unitIso a b).app p).hom ×ₘ ((unitIso b c).app q).hom) := by
  let H : Category.{w} (HomCategory a c) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a c)
        (@pathEval B instB a c)))
  let ep : a ⟶ b := pathEval p
  let eq : b ⟶ c := pathEval q
  let er : a ⟶ c := pathEval (p.comp q)
  let jp : a ⟶ b := 𝟙 a ≫ ep
  let jq : b ⟶ c := 𝟙 b ≫ eq
  let delta : er ≅ ep ≫ eq := pathEvalConcatIso p q
  have hCap :
      pathEvalConcatIso
          ((singletonFunctor a b).obj ep : HomCategory a b)
          ((singletonFunctor b c).obj eq : HomCategory b c) =
        whiskerLeftIso jp (λ_ eq).symm :=
    @pathEvalConcatIso_singleton B instB a b c ep.toPath eq
  have hCapInv :
      (pathEvalConcatIso
        ((singletonFunctor a b).obj ep : HomCategory a b)
        ((singletonFunctor b c).obj eq : HomCategory b c)).inv =
        jp ◁ (λ_ eq).hom :=
    congrArg (fun e : jp ≫ eq ≅ jp ≫ jq => e.inv) hCap
  have hImage :
      ((concatFunctor a b c).map
        (((unitIso a b).app p).hom ×ₘ ((unitIso b c).app q).hom)).hom =
        delta.hom ≫ (λ_ ep).inv ▷ eq ≫ jp ◁ (λ_ eq).inv ≫
          (pathEvalConcatIso
            ((singletonFunctor a b).obj ep : HomCategory a b)
            ((singletonFunctor b c).obj eq : HomCategory b c)).inv := by
    have h0 := congrArg
      (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
          (p.comp q) (((singletonFunctor a b).obj ep).comp
            ((singletonFunctor b c).obj eq)) => z.hom)
      (@concatFunctor_map B instB a b c
        p ((singletonFunctor a b).obj ep) q ((singletonFunctor b c).obj eq)
        ((unitIso a b).app p).hom ((unitIso b c).app q).hom)
    change
      ((concatFunctor a b c).map
        (((unitIso a b).app p).hom ×ₘ ((unitIso b c).app q).hom)).hom =
        delta.hom ≫ (λ_ ep).inv ▷ eq ≫ jp ◁ (λ_ eq).inv ≫
          (pathEvalConcatIso
            ((singletonFunctor a b).obj ep : HomCategory a b)
            ((singletonFunctor b c).obj eq : HomCategory b c)).inv at h0
    exact h0
  have hImageCanonical :
      ((concatFunctor a b c).map
        (((unitIso a b).app p).hom ×ₘ ((unitIso b c).app q).hom)).hom =
        delta.hom ≫ (λ_ ep).inv ▷ eq ≫ jp ◁ (λ_ eq).inv ≫
          jp ◁ (λ_ eq).hom :=
    hImage.trans
      (congrArg (fun z : jp ≫ jq ⟶ jp ≫ eq =>
        delta.hom ≫ (λ_ ep).inv ▷ eq ≫ jp ◁ (λ_ eq).inv ≫ z) hCapInv)
  have hN :
      (λ_ er).inv ≫ 𝟙 a ◁ delta.hom =
        delta.hom ≫ (λ_ (ep ≫ eq)).inv :=
    (Bicategory.leftUnitor_inv_naturality delta.hom).symm
  have hA :
      (λ_ (ep ≫ eq)).inv ≫ (α_ (𝟙 a) ep eq).inv =
        (λ_ ep).inv ▷ eq :=
    (Bicategory.leftUnitor_inv_whiskerRight ep eq).symm
  have hLeft :
      (λ_ er).inv ≫ 𝟙 a ◁ delta.hom ≫ (α_ (𝟙 a) ep eq).inv =
        delta.hom ≫ (λ_ ep).inv ▷ eq :=
    ((instB.homCategory a c).assoc
      (λ_ er).inv (𝟙 a ◁ delta.hom) (α_ (𝟙 a) ep eq).inv).symm.trans
      ((congrArg (fun z : er ⟶ 𝟙 a ≫ (ep ≫ eq) =>
        z ≫ (α_ (𝟙 a) ep eq).inv) hN).trans
        (((instB.homCategory a c).assoc
          delta.hom (λ_ (ep ≫ eq)).inv (α_ (𝟙 a) ep eq).inv).trans
          (congrArg (fun z : ep ≫ eq ⟶ jp ≫ eq => delta.hom ≫ z) hA)))
  have hCancel :
      jp ◁ (λ_ eq).inv ≫ jp ◁ (λ_ eq).hom = 𝟙 (jp ≫ eq) :=
    Bicategory.whiskerLeft_inv_hom jp (λ_ eq)
  have hRight :
      delta.hom ≫ (λ_ ep).inv ▷ eq ≫ jp ◁ (λ_ eq).inv ≫
          jp ◁ (λ_ eq).hom =
        delta.hom ≫ (λ_ ep).inv ▷ eq :=
    (congrArg
      (fun z : jp ≫ eq ⟶ jp ≫ eq => delta.hom ≫ (λ_ ep).inv ▷ eq ≫ z)
      hCancel).trans
      (congrArg (fun z : ep ≫ eq ⟶ jp ≫ eq => delta.hom ≫ z)
        ((instB.homCategory a c).comp_id ((λ_ ep).inv ▷ eq)))
  apply InducedCategory.hom_ext (D := (a ⟶ c))
    (F := @pathEval B instB a c)
  change
    (λ_ er).inv ≫ 𝟙 a ◁ delta.hom ≫ (α_ (𝟙 a) ep eq).inv =
      ((concatFunctor a b c).map
        (((unitIso a b).app p).hom ×ₘ ((unitIso b c).app q).hom)).hom
  exact hLeft.trans (hImageCanonical.trans hRight).symm

/-- Factor the same actual square in the native left-first field order. -/
private theorem unitCap_comp_left (a b c : B)
    (p : HomCategory a b) (q : HomCategory b c) :
    ((unitIso a c).app (p.comp q)).hom ≫
        (singletonFunctor a c).map (pathEvalConcatIso p q).hom ≫
        (singletonMapComp (pathEval p) (pathEval q)).hom =
      (concatWhiskerLeftFunctor a b c p).map ((unitIso b c).app q).hom ≫
        (concatWhiskerRightFunctor a b c
          ((singletonFunctor b c).obj (pathEval q))).map ((unitIso a b).app p).hom := by
  let HP : Category.{w} (HomCategory a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let HQ : Category.{w} (HomCategory b c) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver b c)
        (@pathEval B instB b c)))
  let p' : HomCategory a b := (singletonFunctor a b).obj (pathEval p)
  let q' : HomCategory b c := (singletonFunctor b c).obj (pathEval q)
  let up : @Quiver.Hom (HomCategory a b) HP.toCategoryStruct.toQuiver p p' :=
    ((unitIso a b).app p).hom
  let uq : @Quiver.Hom (HomCategory b c) HQ.toCategoryStruct.toQuiver q q' :=
    ((unitIso b c).app q).hom
  let ip : @Quiver.Hom (HomCategory a b) HP.toCategoryStruct.toQuiver p p :=
    @CategoryStruct.id (HomCategory a b) HP.toCategoryStruct p
  let iq : @Quiver.Hom (HomCategory b c) HQ.toCategoryStruct.toQuiver q' q' :=
    @CategoryStruct.id (HomCategory b c) HQ.toCategoryStruct q'
  let V : Category.{w} (HomCategory a b × HomCategory b c) := inferInstance
  have hPair : (ip ×ₘ uq) ≫ (up ×ₘ iq) = up ×ₘ uq := by
    simp only [prod_comp, ip, iq, Category.id_comp, Category.comp_id]
  have hSplit :
      (concatFunctor a b c).map (up ×ₘ uq) =
        (concatWhiskerLeftFunctor a b c p).map uq ≫
          (concatWhiskerRightFunctor a b c q').map up := by
    have h0 :=
      (congrArg
        (fun z : @Quiver.Hom (HomCategory a b × HomCategory b c)
            V.toCategoryStruct.toQuiver (p, q) (p', q') =>
          (concatFunctor a b c).map z) hPair).symm
    have h1 := (concatFunctor a b c).map_comp (ip ×ₘ uq) (up ×ₘ iq)
    exact h0.trans h1
  exact (unitCap_comp a b c p q).trans hSplit

/-- Two-cell naturality of the framed actual unit. -/
private theorem unitNaturality_naturality (a b : B)
    {p q : HomCategory a b} (eta : p ⟶ q) :
    (concatWhiskerRightFunctor a b b (Path.nil : HomCategory b b)).map eta ≫
        (unitNaturality a b q).hom =
      (unitNaturality a b p).hom ≫
        (concatWhiskerLeftFunctor a a b (Path.nil : HomCategory a a)).map
          ((singletonFunctor a b).map ((evaluationFunctor a b).map eta)) := by
  let H : Category.{w} (HomCategory a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let gp : HomCategory a b := (singletonFunctor a b).obj (pathEval p)
  let gq : HomCategory a b := (singletonFunctor a b).obj (pathEval q)
  let m : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver gp gq :=
    (singletonFunctor a b).map ((evaluationFunctor a b).map eta)
  let rp : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
      (p.comp (Path.nil : HomCategory b b)) p :=
    ((concatRightUnitorNatIso a b).app p).hom
  let rq : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
      (q.comp (Path.nil : HomCategory b b)) q :=
    ((concatRightUnitorNatIso a b).app q).hom
  let up : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver p gp :=
    ((unitIso a b).app p).hom
  let uq : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver q gq :=
    ((unitIso a b).app q).hom
  let lp : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
      gp ((Path.nil : HomCategory a a).comp gp) :=
    ((concatLeftUnitorNatIso a b).app gp).inv
  let lq : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
      gq ((Path.nil : HomCategory a a).comp gq) :=
    ((concatLeftUnitorNatIso a b).app gq).inv
  let rm :=
    (concatWhiskerRightFunctor a b b (Path.nil : HomCategory b b)).map eta
  let lm :=
    (concatWhiskerLeftFunctor a a b (Path.nil : HomCategory a a)).map m
  have hR : rm ≫ rq = rp ≫ eta := by
    have h0 := (concatRightUnitorNatIso a b).hom.naturality eta
    change rm ≫ rq = rp ≫ eta at h0
    exact h0
  have hU : eta ≫ uq = up ≫ m := by
    have h0 := (unitIso a b).hom.naturality eta
    change eta ≫ uq = up ≫ m at h0
    exact h0
  have hL : m ≫ lq = lp ≫ lm := by
    have h0 := (concatLeftUnitorNatIso a b).inv.naturality m
    change m ≫ lq = lp ≫ lm at h0
    exact h0
  have hUPost : eta ≫ uq ≫ lq = up ≫ m ≫ lq :=
    (H.assoc eta uq lq).symm.trans
      ((congrArg
        (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
            p gq => z ≫ lq) hU).trans
        (H.assoc up m lq))
  have hChain : rm ≫ rq ≫ uq ≫ lq = rp ≫ up ≫ lp ≫ lm :=
    (H.assoc rm rq (uq ≫ lq)).symm.trans
      ((congrArg
        (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
            (p.comp (Path.nil : HomCategory b b)) q => z ≫ uq ≫ lq) hR).trans
        ((H.assoc rp eta (uq ≫ lq)).trans
          ((congrArg
            (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
                p ((Path.nil : HomCategory a a).comp gq) => rp ≫ z) hUPost).trans
            (congrArg
              (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
                  gp ((Path.nil : HomCategory a a).comp gq) => rp ≫ up ≫ z) hL))))
  have hGrouped :
      (rp ≫ up ≫ lp) ≫ lm = rp ≫ up ≫ lp ≫ lm :=
    (H.assoc rp (up ≫ lp) lm).trans
      (congrArg
        (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
            p ((Path.nil : HomCategory a a).comp gq) => rp ≫ z)
        (H.assoc up lp lm))
  change rm ≫ rq ≫ uq ≫ lq = (rp ≫ up ≫ lp) ≫ lm
  exact hChain.trans hGrouped.symm

/-- Identity compatibility of the actual framed unit, retaining both mapId legs. -/
private theorem unitNaturality_id (a : B) :
    (unitNaturality a a (Path.nil : HomCategory a a)).hom ≫
        (concatWhiskerLeftFunctor a a a (Path.nil : HomCategory a a)).map
          ((singletonFunctor a a).map (structuralPathMapId a).hom ≫
            (singletonMapId a).hom) =
      (concatWhiskerRightFunctor a a a (Path.nil : HomCategory a a)).map
          (@CategoryStruct.id (@HomCategory B instB a a)
            (inferInstance : Category.{w}
              (InducedCategory
                (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
                (@pathEval B instB a a))).toCategoryStruct
            (Path.nil : @HomCategory B instB a a)) ≫
        ((concatLeftUnitorNatIso a a).app (Path.nil : HomCategory a a)).hom ≫
        ((concatRightUnitorNatIso a a).app (Path.nil : HomCategory a a)).inv := by
  let H : Category.{w} (HomCategory a a) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
        (@pathEval B instB a a)))
  let n : HomCategory a a := Path.nil
  let gn : HomCategory a a := (singletonFunctor a a).obj (pathEval n)
  let k : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver gn n :=
    (singletonFunctor a a).map (structuralPathMapId a).hom ≫ (singletonMapId a).hom
  let r : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver (n.comp n) n :=
    ((concatRightUnitorNatIso a a).app n).hom
  let u : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver n gn :=
    ((unitIso a a).app n).hom
  let l : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver gn (n.comp gn) :=
    ((concatLeftUnitorNatIso a a).app gn).inv
  let li : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver n (n.comp n) :=
    ((concatLeftUnitorNatIso a a).app n).inv
  let lh : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver (n.comp n) n :=
    ((concatLeftUnitorNatIso a a).app n).hom
  let ri : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver n (n.comp n) :=
    ((concatRightUnitorNatIso a a).app n).inv
  let lk := (concatWhiskerLeftFunctor a a a n).map k
  let i := @CategoryStruct.id (HomCategory a a) H.toCategoryStruct n
  let mappedI := (concatWhiskerRightFunctor a a a n).map i
  have hL : l ≫ lk = k ≫ li := by
    have h0 := (concatLeftUnitorNatIso a a).inv.naturality k
    change k ≫ li = l ≫ lk at h0
    exact h0.symm
  have hC : u ≫ k = i := by
    have h0 := @comparison_unit_identity B instB a
    change u ≫ k = i at h0
    exact h0
  have hCPost : u ≫ k ≫ li = li :=
    (H.assoc u k li).symm.trans
      ((congrArg
        (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver n n =>
          z ≫ li) hC).trans (H.id_comp li))
  have eUnit := @Bicategory.unitors_equal (Paths B)
    (@stringBicategory B instB) (a : Paths B)
  have eInv := @Bicategory.unitors_inv_equal (Paths B)
    (@stringBicategory B instB) (a : Paths B)
  change lh = r at eUnit
  change li = ri at eInv
  have hFrame : r ≫ li = lh ≫ ri :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
          (n.comp n) n => z ≫ li) eUnit.symm).trans
      (congrArg
        (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
            n (n.comp n) => lh ≫ z) eInv)
  have hMapI :
      mappedI = @CategoryStruct.id (HomCategory a a) H.toCategoryStruct (n.comp n) :=
    @Functor.map_id (HomCategory a a) H (HomCategory a a) H
      (concatWhiskerRightFunctor a a a n) n
  have hRight : mappedI ≫ lh ≫ ri = lh ≫ ri :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
          (n.comp n) (n.comp n) => z ≫ lh ≫ ri) hMapI).trans
      (H.id_comp (lh ≫ ri))
  have hChain : r ≫ u ≫ l ≫ lk = lh ≫ ri :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
          gn (n.comp n) => r ≫ u ≫ z) hL).trans
      ((congrArg
        (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
            n (n.comp n) => r ≫ z) hCPost).trans hFrame)
  have hGrouped :
      (r ≫ u ≫ l) ≫ lk = r ≫ u ≫ l ≫ lk :=
    (H.assoc r (u ≫ l) lk).trans
      (congrArg
        (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
            n (n.comp n) => r ≫ z) (H.assoc u l lk))
  change (r ≫ u ≫ l) ≫ lk = mappedI ≫ lh ≫ ri
  exact (hGrouped.trans hChain).trans hRight.symm

/-- Compositor compatibility of the actual framed unit in the native field order. -/
private theorem unitNaturality_comp (a b c : B)
    (p : HomCategory a b) (q : HomCategory b c) :
    (unitNaturality a c (p.comp q)).hom ≫
        (concatWhiskerLeftFunctor a a c (Path.nil : HomCategory a a)).map
          ((singletonFunctor a c).map (pathEvalConcatIso p q).hom ≫
            (singletonMapComp (pathEval p) (pathEval q)).hom) =
      (concatWhiskerRightFunctor a c c (Path.nil : HomCategory c c)).map
          (@CategoryStruct.id (@HomCategory B instB a c)
            (inferInstance : Category.{w}
              (InducedCategory
                (@Quiver.Hom B instB.toCategoryStruct.toQuiver a c)
                (@pathEval B instB a c))).toCategoryStruct
            (p.comp q : @HomCategory B instB a c)) ≫
        ((concatAssociatorNatIso a b c c).app
          (p, (q, (Path.nil : HomCategory c c)))).hom ≫
        (concatWhiskerLeftFunctor a b c p).map (unitNaturality b c q).hom ≫
        ((concatAssociatorNatIso a b b c).app
          (p, ((Path.nil : HomCategory b b),
            (singletonFunctor b c).obj (pathEval q)))).inv ≫
        (concatWhiskerRightFunctor a b c
          ((singletonFunctor b c).obj (pathEval q))).map (unitNaturality a b p).hom ≫
        ((concatAssociatorNatIso a a b c).app
          ((Path.nil : HomCategory a a),
            ((singletonFunctor a b).obj (pathEval p),
              (singletonFunctor b c).obj (pathEval q)))).hom := by
  let H : Category.{w} (HomCategory a c) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a c)
        (@pathEval B instB a c)))
  let na : HomCategory a a := Path.nil
  let nb : HomCategory b b := Path.nil
  let nc : HomCategory c c := Path.nil
  let r : HomCategory a c := p.comp q
  let gp : HomCategory a b := (singletonFunctor a b).obj (pathEval p)
  let gq : HomCategory b c := (singletonFunctor b c).obj (pathEval q)
  let gr : HomCategory a c := (singletonFunctor a c).obj (pathEval r)
  let k : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver gr (gp.comp gq) :=
    (singletonFunctor a c).map (pathEvalConcatIso p q).hom ≫
      (singletonMapComp (pathEval p) (pathEval q)).hom
  let ur : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver r gr :=
    ((unitIso a c).app r).hom
  let rr : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver (r.comp nc) r :=
    ((concatRightUnitorNatIso a c).app r).hom
  let lr : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver gr (na.comp gr) :=
    ((concatLeftUnitorNatIso a c).app gr).inv
  let lt : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
      (gp.comp gq) (na.comp (gp.comp gq)) :=
    ((concatLeftUnitorNatIso a c).app (gp.comp gq)).inv
  let lk := (concatWhiskerLeftFunctor a a c na).map k
  let uq := (concatWhiskerLeftFunctor a b c p).map ((unitIso b c).app q).hom
  let up := (concatWhiskerRightFunctor a b c gq).map ((unitIso a b).app p).hom
  let frame : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
      (r.comp nc) (na.comp (gp.comp gq)) :=
    ((concatAssociatorNatIso a b c c).app (p, (q, nc))).hom ≫
      (concatWhiskerLeftFunctor a b c p).map (unitNaturality b c q).hom ≫
      ((concatAssociatorNatIso a b b c).app (p, (nb, gq))).inv ≫
      (concatWhiskerRightFunctor a b c gq).map (unitNaturality a b p).hom ≫
      ((concatAssociatorNatIso a a b c).app (na, (gp, gq))).hom
  have hL : lr ≫ lk = k ≫ lt := by
    have h0 := (concatLeftUnitorNatIso a c).inv.naturality k
    change k ≫ lt = lr ≫ lk at h0
    exact h0.symm
  have hC : ur ≫ k = uq ≫ up := by
    have h0 := @unitCap_comp_left B instB a b c p q
    change ur ≫ k = uq ≫ up at h0
    exact h0
  have hCPost : ur ≫ k ≫ lt = uq ≫ up ≫ lt :=
    (H.assoc ur k lt).symm.trans
      ((congrArg
        (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
            r (gp.comp gq) => z ≫ lt) hC).trans
        (H.assoc uq up lt))
  have hFrame : rr ≫ uq ≫ up ≫ lt = frame := by
    have h0 := @unitCapCompositionFrame (Paths B) (@stringBicategory B instB)
      (a : Paths B) (b : Paths B) (c : Paths B) p gp q gq
      ((unitIso a b).app p) ((unitIso b c).app q)
    change rr ≫ uq ≫ up ≫ lt = frame at h0
    exact h0
  let i := @CategoryStruct.id (HomCategory a c) H.toCategoryStruct r
  let mappedI := (concatWhiskerRightFunctor a c c nc).map i
  have hMapI :
      mappedI = @CategoryStruct.id (HomCategory a c) H.toCategoryStruct (r.comp nc) :=
    @Functor.map_id (HomCategory a c) H (HomCategory a c) H
      (concatWhiskerRightFunctor a c c nc) r
  have hRight : mappedI ≫ frame = frame :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
          (r.comp nc) (r.comp nc) => z ≫ frame) hMapI).trans (H.id_comp frame)
  have hChain : rr ≫ ur ≫ lr ≫ lk = frame :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
          gr (na.comp (gp.comp gq)) => rr ≫ ur ≫ z) hL).trans
      ((congrArg
        (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
            r (na.comp (gp.comp gq)) => rr ≫ z) hCPost).trans hFrame)
  have hGrouped :
      (rr ≫ ur ≫ lr) ≫ lk = rr ≫ ur ≫ lr ≫ lk :=
    (H.assoc rr (ur ≫ lr) lk).trans
      (congrArg
        (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
            r (na.comp (gp.comp gq)) => rr ≫ z) (H.assoc ur lr lk))
  change (rr ≫ ur ≫ lr) ≫ lk = mappedI ≫ frame
  exact (hGrouped.trans hChain).trans hRight.symm

/-- The actual adjunction-direction unit, from the identity on strings to
evaluation followed by the specified singleton. Its components are empty words;
the opposite direction required by native QuasiInverse.unitEquiv is not asserted here. -/
def unitStrongTrans :
    @Pseudofunctor.StrongTrans (Paths B) (@stringBicategory B instB)
      (Paths B) (@stringBicategory B instB)
      (@Pseudofunctor.id (Paths B) (@stringBicategory B instB))
      (@Pseudofunctor.comp (Paths B) (@stringBicategory B instB)
        B instB (Paths B) (@stringBicategory B instB)
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)) := by
  let homCats (a b : B) : Category.{w} (HomCategory a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let naturalities (a b : B) (p : HomCategory a b) :
      @Iso (HomCategory a b) (homCats a b)
        (p.comp (Path.nil : HomCategory b b))
        ((Path.nil : HomCategory a a).comp
          ((singletonFunctor a b).obj (pathEval p))) :=
    (@concatRightUnitorNatIso B instB a b).app p ≪≫ (@unitIso B instB a b).app p ≪≫
      ((@concatLeftUnitorNatIso B instB a b).app
        ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p))).symm
  letI : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
  exact {
    app a := Path.nil
    naturality {a b} p := naturalities (a : B) (b : B) p
    naturality_naturality {a b} {f g} eta := by
      exact @unitNaturality_naturality B instB (a : B) (b : B) f g eta
    naturality_id a := by
      exact @unitNaturality_id B instB (a : B)
    naturality_comp {a b c} f g := by
      exact @unitNaturality_comp B instB (a : B) (b : B) (c : B) f g
  }

/-- The actual component is the empty path, not the singleton identity. -/
theorem unitStrongTrans_app (a : B) :
    let S := @stringBicategory B instB
    let F := @Pseudofunctor.id (Paths B) S
    let G := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    @Pseudofunctor.StrongTrans.app (Paths B) S (Paths B) S F G
        (@unitStrongTrans B instB) (a : Paths B) =
      (Path.nil : @HomCategory B instB a a) :=
  rfl

/-- The full naturality Iso uses the actual chosen hom-unit and unitors. -/
theorem unitStrongTrans_naturality (a b : B) (p : HomCategory a b) :
    let S := @stringBicategory B instB
    let F := @Pseudofunctor.id (Paths B) S
    let G := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    @Pseudofunctor.StrongTrans.naturality (Paths B) S (Paths B) S F G
        (@unitStrongTrans B instB) (a : Paths B) (b : Paths B) p =
      (@concatRightUnitorNatIso B instB a b).app p ≪≫ (@unitIso B instB a b).app p ≪≫
        ((@concatLeftUnitorNatIso B instB a b).app
          ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p))).symm :=
  rfl

/-- The complete three-factor naturality hom, with the genuine unequal-length unit. -/
theorem unitStrongTrans_naturality_hom (a b : B) (p : HomCategory a b) :
    let S := @stringBicategory B instB
    let F := @Pseudofunctor.id (Paths B) S
    let G := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    (@Pseudofunctor.StrongTrans.naturality (Paths B) S (Paths B) S F G
        (@unitStrongTrans B instB) (a : Paths B) (b : Paths B) p).hom =
      ((@concatRightUnitorNatIso B instB a b).app p).hom ≫
        ((@unitIso B instB a b).app p).hom ≫
        ((@concatLeftUnitorNatIso B instB a b).app
          ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p))).inv :=
  rfl

end CategoryTheory.Bicategory.StrictificationHom

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver
open scoped CategoryTheory.Prod

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- Reverse naturality uses the same chosen unit inverse and actual unitors. -/
private def inverseUnitNaturality (a b : B) (p : HomCategory a b) :
    @Iso (HomCategory a b) (inferInstance : Category.{w} (HomCategory a b))
      (((singletonFunctor a b).obj (pathEval p)).comp
        (Path.nil : HomCategory b b))
      ((Path.nil : HomCategory a a).comp p) :=
  (concatRightUnitorNatIso a b).app ((singletonFunctor a b).obj (pathEval p)) ≪≫
    ((unitIso a b).app p).symm ≪≫ ((concatLeftUnitorNatIso a b).app p).symm

/-- The reverse identity cap is the actual composite mapId, by native Iso cancellation. -/
private theorem inverseUnitCap_id (a : B) :
    ((unitIso a a).app (Path.nil : HomCategory a a)).inv =
      (singletonFunctor a a).map (structuralPathMapId a).hom ≫
        (singletonMapId a).hom := by
  let H : Category.{w} (HomCategory a a) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
        (@pathEval B instB a a)))
  let n : HomCategory a a := Path.nil
  let gn : HomCategory a a := (singletonFunctor a a).obj (pathEval n)
  let u : @Iso (HomCategory a a) H n gn := (unitIso a a).app n
  let k : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver gn n :=
    (singletonFunctor a a).map (structuralPathMapId a).hom ≫ (singletonMapId a).hom
  have hC : u.hom ≫ k = @CategoryStruct.id (HomCategory a a) H.toCategoryStruct n := by
    have h0 := @comparison_unit_identity B instB a
    change u.hom ≫ k = @CategoryStruct.id (HomCategory a a) H.toCategoryStruct n at h0
    exact h0
  change u.inv = k
  exact ((Iso.hom_comp_eq_id u).mp hC).symm

/-- Reverse compositor compatibility is the inverse of the actual forward
square, with native exchange putting the inverse factors in field order. -/
private theorem inverseUnitCap_comp (a b c : B)
    (p : HomCategory a b) (q : HomCategory b c) :
    ((unitIso a c).app (p.comp q)).inv =
      ((singletonFunctor a c).map (pathEvalConcatIso p q).hom ≫
        (singletonMapComp (pathEval p) (pathEval q)).hom) ≫
      (concatWhiskerLeftFunctor a b c
        ((singletonFunctor a b).obj (pathEval p))).map ((unitIso b c).app q).inv ≫
      (concatWhiskerRightFunctor a b c q).map ((unitIso a b).app p).inv := by
  let H : Category.{w} (HomCategory a c) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a c)
        (@pathEval B instB a c)))
  let r : HomCategory a c := p.comp q
  let gp : HomCategory a b := (singletonFunctor a b).obj (pathEval p)
  let gq : HomCategory b c := (singletonFunctor b c).obj (pathEval q)
  let gr : HomCategory a c := (singletonFunctor a c).obj (pathEval r)
  let u : @Iso (HomCategory a c) H r gr := (unitIso a c).app r
  let cap : @Iso (HomCategory a c) H gr (gp.comp gq) :=
    (singletonFunctor a c).mapIso (pathEvalConcatIso p q) ≪≫
      singletonMapComp (pathEval p) (pathEval q)
  let d : @Iso (HomCategory a c) H r (gp.comp gq) :=
    (concatWhiskerLeftFunctor a b c p).mapIso ((unitIso b c).app q) ≪≫
      (concatWhiskerRightFunctor a b c gq).mapIso ((unitIso a b).app p)
  have hC : u.hom ≫ cap.hom = d.hom := by
    have h0 := @unitCap_comp_left B instB a b c p q
    change u.hom ≫ cap.hom = d.hom at h0
    exact h0
  have hPre : u.inv ≫ u.hom ≫ cap.hom = u.inv ≫ d.hom :=
    congrArg
      (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
          r (gp.comp gq) => u.inv ≫ z) hC
  have hCanceled : (u.inv ≫ u.hom) ≫ cap.hom = cap.hom :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
          gr gr => z ≫ cap.hom) u.inv_hom_id).trans (H.id_comp cap.hom)
  have hN : u.inv ≫ d.hom = cap.hom :=
    hPre.symm.trans
      ((H.assoc u.inv u.hom cap.hom).symm.trans hCanceled)
  have hInverse : u.inv = cap.hom ≫ d.inv :=
    (Iso.eq_comp_inv d).mpr hN
  have hExchange :
      (concatWhiskerLeftFunctor a b c gp).map ((unitIso b c).app q).inv ≫
          (concatWhiskerRightFunctor a b c q).map ((unitIso a b).app p).inv =
        d.inv := by
    have h0 := @Bicategory.whisker_exchange (Paths B) (@stringBicategory B instB)
      (a : Paths B) (b : Paths B) (c : Paths B) gp p gq q
      ((unitIso a b).app p).inv ((unitIso b c).app q).inv
    change
      (concatWhiskerLeftFunctor a b c gp).map ((unitIso b c).app q).inv ≫
          (concatWhiskerRightFunctor a b c q).map ((unitIso a b).app p).inv =
        d.inv at h0
    exact h0
  change
    u.inv = cap.hom ≫
      (concatWhiskerLeftFunctor a b c gp).map ((unitIso b c).app q).inv ≫
        (concatWhiskerRightFunctor a b c q).map ((unitIso a b).app p).inv
  exact hInverse.trans
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
          (gp.comp gq) r => cap.hom ≫ z) hExchange.symm)

/-- Naturality of the inverse unit is the actual inverse hom-unit naturality,
framed by the native right and inverse left unitors. -/
private theorem inverseUnitNaturality_naturality (a b : B)
    {p q : HomCategory a b} (eta : p ⟶ q) :
    (concatWhiskerRightFunctor a b b (Path.nil : HomCategory b b)).map
        ((singletonFunctor a b).map ((evaluationFunctor a b).map eta)) ≫
      (inverseUnitNaturality a b q).hom =
    (inverseUnitNaturality a b p).hom ≫
      (concatWhiskerLeftFunctor a a b (Path.nil : HomCategory a a)).map eta := by
  let H : Category.{w} (HomCategory a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let gp : HomCategory a b := (singletonFunctor a b).obj (pathEval p)
  let gq : HomCategory a b := (singletonFunctor a b).obj (pathEval q)
  let m : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver gp gq :=
    (singletonFunctor a b).map ((evaluationFunctor a b).map eta)
  let rp : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
      (gp.comp (Path.nil : HomCategory b b)) gp :=
    ((concatRightUnitorNatIso a b).app gp).hom
  let rq : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
      (gq.comp (Path.nil : HomCategory b b)) gq :=
    ((concatRightUnitorNatIso a b).app gq).hom
  let up : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver gp p :=
    ((unitIso a b).app p).inv
  let uq : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver gq q :=
    ((unitIso a b).app q).inv
  let lp : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
      p ((Path.nil : HomCategory a a).comp p) :=
    ((concatLeftUnitorNatIso a b).app p).inv
  let lq : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
      q ((Path.nil : HomCategory a a).comp q) :=
    ((concatLeftUnitorNatIso a b).app q).inv
  let rm := (concatWhiskerRightFunctor a b b (Path.nil : HomCategory b b)).map m
  let lm := (concatWhiskerLeftFunctor a a b (Path.nil : HomCategory a a)).map eta
  have hR : rm ≫ rq = rp ≫ m := by
    have h0 := (concatRightUnitorNatIso a b).hom.naturality m
    change rm ≫ rq = rp ≫ m at h0
    exact h0
  have hU : m ≫ uq = up ≫ eta := by
    have h0 := (unitIso a b).inv.naturality eta
    change m ≫ uq = up ≫ eta at h0
    exact h0
  have hL : eta ≫ lq = lp ≫ lm := by
    have h0 := (concatLeftUnitorNatIso a b).inv.naturality eta
    change eta ≫ lq = lp ≫ lm at h0
    exact h0
  have hUPost : m ≫ uq ≫ lq = up ≫ eta ≫ lq :=
    (H.assoc m uq lq).symm.trans
      ((congrArg
        (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
            gp q => z ≫ lq) hU).trans (H.assoc up eta lq))
  have hChain : rm ≫ rq ≫ uq ≫ lq = rp ≫ up ≫ lp ≫ lm :=
    (H.assoc rm rq (uq ≫ lq)).symm.trans
      ((congrArg
        (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
            (gp.comp (Path.nil : HomCategory b b)) gq => z ≫ uq ≫ lq) hR).trans
        ((H.assoc rp m (uq ≫ lq)).trans
          ((congrArg
            (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
                gp ((Path.nil : HomCategory a a).comp q) => rp ≫ z) hUPost).trans
            (congrArg
              (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
                  p ((Path.nil : HomCategory a a).comp q) => rp ≫ up ≫ z) hL))))
  have hGrouped : (rp ≫ up ≫ lp) ≫ lm = rp ≫ up ≫ lp ≫ lm :=
    (H.assoc rp (up ≫ lp) lm).trans
      (congrArg
        (fun z : @Quiver.Hom (HomCategory a b) H.toCategoryStruct.toQuiver
            gp ((Path.nil : HomCategory a a).comp q) => rp ≫ z) (H.assoc up lp lm))
  change rm ≫ rq ≫ uq ≫ lq = (rp ≫ up ≫ lp) ≫ lm
  exact hChain.trans hGrouped.symm

/-- The reverse unity field retains the real composite mapId on its source. -/
private theorem inverseUnitNaturality_id (a : B) :
    (inverseUnitNaturality a a (Path.nil : HomCategory a a)).hom ≫
        (concatWhiskerLeftFunctor a a a (Path.nil : HomCategory a a)).map
          (@CategoryStruct.id (@HomCategory B instB a a)
            (inferInstance : Category.{w}
              (InducedCategory
                (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
                (@pathEval B instB a a))).toCategoryStruct
            (Path.nil : @HomCategory B instB a a)) =
      (concatWhiskerRightFunctor a a a (Path.nil : HomCategory a a)).map
          ((singletonFunctor a a).map (structuralPathMapId a).hom ≫
            (singletonMapId a).hom) ≫
        ((concatLeftUnitorNatIso a a).app (Path.nil : HomCategory a a)).hom ≫
        ((concatRightUnitorNatIso a a).app (Path.nil : HomCategory a a)).inv := by
  let H : Category.{w} (HomCategory a a) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
        (@pathEval B instB a a)))
  let n : HomCategory a a := Path.nil
  let gn : HomCategory a a := (singletonFunctor a a).obj (pathEval n)
  let k : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver gn n :=
    (singletonFunctor a a).map (structuralPathMapId a).hom ≫ (singletonMapId a).hom
  let r : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver (gn.comp n) gn :=
    ((concatRightUnitorNatIso a a).app gn).hom
  let u : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver gn n :=
    ((unitIso a a).app n).inv
  let li : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver n (n.comp n) :=
    ((concatLeftUnitorNatIso a a).app n).inv
  let lh : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver (n.comp n) n :=
    ((concatLeftUnitorNatIso a a).app n).hom
  let rh : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver (n.comp n) n :=
    ((concatRightUnitorNatIso a a).app n).hom
  let ri : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver n (n.comp n) :=
    ((concatRightUnitorNatIso a a).app n).inv
  let i := @CategoryStruct.id (HomCategory a a) H.toCategoryStruct n
  let mappedI := (concatWhiskerLeftFunctor a a a n).map i
  let mappedK := (concatWhiskerRightFunctor a a a n).map k
  have hMapI :
      mappedI = @CategoryStruct.id (HomCategory a a) H.toCategoryStruct (n.comp n) :=
    @Functor.map_id (HomCategory a a) H (HomCategory a a) H
      (concatWhiskerLeftFunctor a a a n) n
  have hDrop : (r ≫ u ≫ li) ≫ mappedI = r ≫ u ≫ li :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
          (n.comp n) (n.comp n) => (r ≫ u ≫ li) ≫ z) hMapI).trans
      (H.comp_id (r ≫ u ≫ li))
  have hC : u = k := by
    have h0 := @inverseUnitCap_id B instB a
    change u = k at h0
    exact h0
  have hR : r ≫ k = mappedK ≫ rh := by
    have h0 := (concatRightUnitorNatIso a a).hom.naturality k
    change mappedK ≫ rh = r ≫ k at h0
    exact h0.symm
  have eUnit := @Bicategory.unitors_equal (Paths B)
    (@stringBicategory B instB) (a : Paths B)
  have eInv := @Bicategory.unitors_inv_equal (Paths B)
    (@stringBicategory B instB) (a : Paths B)
  change lh = rh at eUnit
  change li = ri at eInv
  have hFrame : rh ≫ li = lh ≫ ri :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
          (n.comp n) n => z ≫ li) eUnit.symm).trans
      (congrArg
        (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
            n (n.comp n) => lh ≫ z) eInv)
  have hNext : r ≫ u ≫ li = mappedK ≫ lh ≫ ri :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
          gn n => r ≫ z ≫ li) hC).trans
      ((H.assoc r k li).symm.trans
        ((congrArg
          (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
              (gn.comp n) n => z ≫ li) hR).trans
          ((H.assoc mappedK rh li).trans
            (congrArg
              (fun z : @Quiver.Hom (HomCategory a a) H.toCategoryStruct.toQuiver
                  (n.comp n) (n.comp n) => mappedK ≫ z) hFrame))))
  change (r ≫ u ≫ li) ≫ mappedI = mappedK ≫ lh ≫ ri
  exact hDrop.trans hNext

/-- The reverse composition field keeps the genuine E.compI compositor and
derives its structural frame from the checked inverse cap square. -/
private theorem inverseUnitNaturality_comp (a b c : B)
    (p : HomCategory a b) (q : HomCategory b c) :
    (inverseUnitNaturality a c (p.comp q)).hom ≫
        (concatWhiskerLeftFunctor a a c (Path.nil : HomCategory a a)).map
          (@CategoryStruct.id (@HomCategory B instB a c)
            (inferInstance : Category.{w}
              (InducedCategory
                (@Quiver.Hom B instB.toCategoryStruct.toQuiver a c)
                (@pathEval B instB a c))).toCategoryStruct
            (p.comp q : @HomCategory B instB a c)) =
      (concatWhiskerRightFunctor a c c (Path.nil : HomCategory c c)).map
          ((singletonFunctor a c).map (pathEvalConcatIso p q).hom ≫
            (singletonMapComp (pathEval p) (pathEval q)).hom) ≫
        ((concatAssociatorNatIso a b c c).app
          ((singletonFunctor a b).obj (pathEval p),
            ((singletonFunctor b c).obj (pathEval q),
              (Path.nil : HomCategory c c)))).hom ≫
        (concatWhiskerLeftFunctor a b c
          ((singletonFunctor a b).obj (pathEval p))).map
            (inverseUnitNaturality b c q).hom ≫
        ((concatAssociatorNatIso a b b c).app
          ((singletonFunctor a b).obj (pathEval p),
            ((Path.nil : HomCategory b b), q))).inv ≫
        (concatWhiskerRightFunctor a b c q).map (inverseUnitNaturality a b p).hom ≫
        ((concatAssociatorNatIso a a b c).app
          ((Path.nil : HomCategory a a), (p, q))).hom := by
  let H : Category.{w} (HomCategory a c) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a c)
        (@pathEval B instB a c)))
  let na : HomCategory a a := Path.nil
  let nb : HomCategory b b := Path.nil
  let nc : HomCategory c c := Path.nil
  let r : HomCategory a c := p.comp q
  let gp : HomCategory a b := (singletonFunctor a b).obj (pathEval p)
  let gq : HomCategory b c := (singletonFunctor b c).obj (pathEval q)
  let gr : HomCategory a c := (singletonFunctor a c).obj (pathEval r)
  let k : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver gr (gp.comp gq) :=
    (singletonFunctor a c).map (pathEvalConcatIso p q).hom ≫
      (singletonMapComp (pathEval p) (pathEval q)).hom
  let rho : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver (gr.comp nc) gr :=
    ((concatRightUnitorNatIso a c).app gr).hom
  let u : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver gr r :=
    ((unitIso a c).app r).inv
  let li : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver r (na.comp r) :=
    ((concatLeftUnitorNatIso a c).app r).inv
  let rt : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
      ((gp.comp gq).comp nc) (gp.comp gq) :=
    ((concatRightUnitorNatIso a c).app (gp.comp gq)).hom
  let lp := (concatWhiskerLeftFunctor a b c gp).map ((unitIso b c).app q).inv
  let rp := (concatWhiskerRightFunctor a b c q).map ((unitIso a b).app p).inv
  let mappedK := (concatWhiskerRightFunctor a c c nc).map k
  let frame : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
      ((gp.comp gq).comp nc) (na.comp r) :=
    ((concatAssociatorNatIso a b c c).app (gp, (gq, nc))).hom ≫
      (concatWhiskerLeftFunctor a b c gp).map (inverseUnitNaturality b c q).hom ≫
      ((concatAssociatorNatIso a b b c).app (gp, (nb, q))).inv ≫
      (concatWhiskerRightFunctor a b c q).map (inverseUnitNaturality a b p).hom ≫
      ((concatAssociatorNatIso a a b c).app (na, (p, q))).hom
  have hC : u = k ≫ lp ≫ rp := by
    have h0 := @inverseUnitCap_comp B instB a b c p q
    change u = k ≫ lp ≫ rp at h0
    exact h0
  have hCPost : u ≫ li = k ≫ lp ≫ rp ≫ li :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
          gr r => z ≫ li) hC).trans
      ((H.assoc k (lp ≫ rp) li).trans
        (congrArg
          (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
              (gp.comp gq) (na.comp r) => k ≫ z) (H.assoc lp rp li)))
  have hR : rho ≫ k = mappedK ≫ rt := by
    have h0 := (concatRightUnitorNatIso a c).hom.naturality k
    change mappedK ≫ rt = rho ≫ k at h0
    exact h0.symm
  have hFrame : rt ≫ lp ≫ rp ≫ li = frame := by
    have h0 := @unitCapCompositionFrame (Paths B) (@stringBicategory B instB)
      (a : Paths B) (b : Paths B) (c : Paths B) gp p gq q
      ((unitIso a b).app p).symm ((unitIso b c).app q).symm
    change rt ≫ lp ≫ rp ≫ li = frame at h0
    exact h0
  have hNext : rho ≫ u ≫ li = mappedK ≫ frame :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
          gr (na.comp r) => rho ≫ z) hCPost).trans
      ((H.assoc rho k (lp ≫ rp ≫ li)).symm.trans
        ((congrArg
          (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
              (gr.comp nc) (gp.comp gq) => z ≫ lp ≫ rp ≫ li) hR).trans
          ((H.assoc mappedK rt (lp ≫ rp ≫ li)).trans
            (congrArg
              (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
                  ((gp.comp gq).comp nc) (na.comp r) => mappedK ≫ z) hFrame))))
  let i := @CategoryStruct.id (HomCategory a c) H.toCategoryStruct r
  let mappedI := (concatWhiskerLeftFunctor a a c na).map i
  have hMapI :
      mappedI = @CategoryStruct.id (HomCategory a c) H.toCategoryStruct (na.comp r) :=
    @Functor.map_id (HomCategory a c) H (HomCategory a c) H
      (concatWhiskerLeftFunctor a a c na) r
  have hDrop :
      (rho ≫ u ≫ li) ≫ mappedI = rho ≫ u ≫ li :=
    (congrArg
      (fun z : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
          (na.comp r) (na.comp r) => (rho ≫ u ≫ li) ≫ z) hMapI).trans
      (H.comp_id (rho ≫ u ≫ li))
  change (rho ≫ u ≫ li) ≫ mappedI = mappedK ≫ frame
  exact hDrop.trans hNext

/-- The complete reverse unit strong transformation. Its source is
evaluation followed by the singleton; its target is the identity on strings. -/
def inverseUnitStrongTrans :
    @Pseudofunctor.StrongTrans (Paths B) (@stringBicategory B instB)
      (Paths B) (@stringBicategory B instB)
      (@Pseudofunctor.comp (Paths B) (@stringBicategory B instB)
        B instB (Paths B) (@stringBicategory B instB)
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB))
      (@Pseudofunctor.id (Paths B) (@stringBicategory B instB)) := by
  let homCats (a b : B) : Category.{w} (HomCategory a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let naturalities (a b : B) (p : HomCategory a b) :
      @Iso (HomCategory a b) (homCats a b)
        (((singletonFunctor a b).obj (pathEval p)).comp
          (Path.nil : HomCategory b b))
        ((Path.nil : HomCategory a a).comp p) :=
    (@concatRightUnitorNatIso B instB a b).app
        ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p)) ≪≫
      ((@unitIso B instB a b).app p).symm ≪≫
      ((@concatLeftUnitorNatIso B instB a b).app p).symm
  letI : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
  exact {
    app a := Path.nil
    naturality {a b} p := naturalities (a : B) (b : B) p
    naturality_naturality {a b} {f g} eta := by
      exact @inverseUnitNaturality_naturality B instB (a : B) (b : B) f g eta
    naturality_id a := by
      exact @inverseUnitNaturality_id B instB (a : B)
    naturality_comp {a b c} f g := by
      exact @inverseUnitNaturality_comp B instB (a : B) (b : B) (c : B) f g
  }

/-- The reverse component is also the genuine empty word. -/
theorem inverseUnitStrongTrans_app (a : B) :
    let S := @stringBicategory B instB
    let G := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    let F := @Pseudofunctor.id (Paths B) S
    @Pseudofunctor.StrongTrans.app (Paths B) S (Paths B) S G F
        (@inverseUnitStrongTrans B instB) (a : Paths B) =
      (Path.nil : @HomCategory B instB a a) :=
  rfl

/-- The whole reverse naturality Iso retains the same chosen unit inverse. -/
theorem inverseUnitStrongTrans_naturality (a b : B) (p : HomCategory a b) :
    let S := @stringBicategory B instB
    let G := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    let F := @Pseudofunctor.id (Paths B) S
    @Pseudofunctor.StrongTrans.naturality (Paths B) S (Paths B) S G F
        (@inverseUnitStrongTrans B instB) (a : Paths B) (b : Paths B) p =
      (@concatRightUnitorNatIso B instB a b).app
          ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p)) ≪≫
        ((@unitIso B instB a b).app p).symm ≪≫
        ((@concatLeftUnitorNatIso B instB a b).app p).symm :=
  rfl

/-- The full reverse hom formula, with all actual structural factors. -/
theorem inverseUnitStrongTrans_naturality_hom (a b : B) (p : HomCategory a b) :
    let S := @stringBicategory B instB
    let G := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    let F := @Pseudofunctor.id (Paths B) S
    (@Pseudofunctor.StrongTrans.naturality (Paths B) S (Paths B) S G F
        (@inverseUnitStrongTrans B instB) (a : Paths B) (b : Paths B) p).hom =
      ((@concatRightUnitorNatIso B instB a b).app
        ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p))).hom ≫
        ((@unitIso B instB a b).app p).inv ≫
        ((@concatLeftUnitorNatIso B instB a b).app p).inv :=
  rfl

end CategoryTheory.Bicategory.StrictificationHom

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u w₀ v₀ u₀

variable {B : Type u} [instB : Bicategory.{w, v} B]

private theorem unitEquivalenceUnitFrame {C : Type u₀} [Bicategory.{w₀, v₀} C]
    {X Y : C} (A B' : X ⟶ Y) (phi : A ≅ B') :
    A ◁ (ρ_ (𝟙 Y)).inv ≫ (α_ A (𝟙 Y) (𝟙 Y)).inv ≫
        ((ρ_ A).hom ≫ phi.hom ≫ (λ_ B').inv) ▷ 𝟙 Y ≫
        (α_ (𝟙 X) B' (𝟙 Y)).hom ≫
        𝟙 X ◁ ((ρ_ B').hom ≫ phi.inv ≫ (λ_ A).inv) ≫
        (α_ (𝟙 X) (𝟙 X) A).inv =
      ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (ρ_ (𝟙 X)).inv ▷ A := by
  have hNorm :
      A ◁ (ρ_ (𝟙 Y)).inv ≫ (α_ A (𝟙 Y) (𝟙 Y)).inv ≫
          ((ρ_ A).hom ≫ phi.hom ≫ (λ_ B').inv) ▷ 𝟙 Y ≫
          (α_ (𝟙 X) B' (𝟙 Y)).hom ≫
          𝟙 X ◁ ((ρ_ B').hom ≫ phi.inv ≫ (λ_ A).inv) ≫
          (α_ (𝟙 X) (𝟙 X) A).inv =
        (ρ_ A).hom ≫ phi.hom ≫ phi.inv ≫ (λ_ A).inv ≫
          (ρ_ (𝟙 X)).inv ▷ A := by
    bicategory
  have hCancel :
      (ρ_ A).hom ≫ phi.hom ≫ phi.inv ≫ (λ_ A).inv ≫ (ρ_ (𝟙 X)).inv ▷ A =
        ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (ρ_ (𝟙 X)).inv ▷ A := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact Eq.trans hNorm hCancel

private theorem unitEquivalenceCounitFrame {C : Type u₀} [Bicategory.{w₀, v₀} C]
    {X Y : C} (A B' : X ⟶ Y) (phi : A ≅ B') :
    B' ◁ (ρ_ (𝟙 Y)).hom ≫ ((ρ_ B').hom ≫ (λ_ B').inv) =
      (α_ B' (𝟙 Y) (𝟙 Y)).inv ≫
        ((ρ_ B').hom ≫ phi.inv ≫ (λ_ A).inv) ▷ 𝟙 Y ≫
        (α_ (𝟙 X) A (𝟙 Y)).hom ≫
        𝟙 X ◁ ((ρ_ A).hom ≫ phi.hom ≫ (λ_ B').inv) ≫
        (α_ (𝟙 X) (𝟙 X) B').inv ≫ (ρ_ (𝟙 X)).hom ▷ B' := by
  have hNorm :
      (α_ B' (𝟙 Y) (𝟙 Y)).inv ≫
          ((ρ_ B').hom ≫ phi.inv ≫ (λ_ A).inv) ▷ 𝟙 Y ≫
          (α_ (𝟙 X) A (𝟙 Y)).hom ≫
          𝟙 X ◁ ((ρ_ A).hom ≫ phi.hom ≫ (λ_ B').inv) ≫
          (α_ (𝟙 X) (𝟙 X) B').inv ≫ (ρ_ (𝟙 X)).hom ▷ B' =
        B' ◁ (ρ_ (𝟙 Y)).hom ≫ (ρ_ B').hom ≫ phi.inv ≫ phi.hom ≫ (λ_ B').inv := by
    bicategory
  have hCancel :
      B' ◁ (ρ_ (𝟙 Y)).hom ≫ (ρ_ B').hom ≫ phi.inv ≫ phi.hom ≫ (λ_ B').inv =
        B' ◁ (ρ_ (𝟙 Y)).hom ≫ ((ρ_ B').hom ≫ (λ_ B').inv) := by
    simp only [Iso.inv_hom_id_assoc]
  exact (Eq.trans hNorm hCancel).symm

/-- Full naturality for the identity-to-forward/reverse loop modification. -/
private theorem unitLoop_naturality (a b : B) (p : HomCategory a b) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    (@concatWhiskerLeftFunctor B instB a b b p).map
        (((@concatRightUnitorNatIso B instB b b).app
          (Path.nil : @HomCategory B instB b b)).inv) ≫
      ((@Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S F0 K F0
        (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB)).naturality p).hom =
    ((@Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S F0).naturality p).hom ≫
      (@concatWhiskerRightFunctor B instB a a b p).map
        (((@concatRightUnitorNatIso B instB a a).app
          (Path.nil : @HomCategory B instB a a)).inv) := by
  let H : Category.{w} (HomCategory a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let nA : HomCategory a a := Path.nil
  let nB : HomCategory b b := Path.nil
  let rhoA := (@concatRightUnitorNatIso B instB a a).app nA
  let rhoB := (@concatRightUnitorNatIso B instB b b).app nB
  let gp : HomCategory a b := (singletonFunctor a b).obj (pathEval p)
  let U := (@unitIso B instB a b).app p
  let left0 := (@concatWhiskerLeftFunctor B instB a b b p).map rhoB.inv
  let right0 := (@concatWhiskerRightFunctor B instB a a b p).map rhoA.inv
  let S := @stringBicategory B instB
  have hFrame := @unitEquivalenceUnitFrame (Paths B) S
    (a : Paths B) (b : Paths B) p gp U
  have hForward := @unitStrongTrans_naturality_hom B instB a b p
  have hReverse := @inverseUnitStrongTrans_naturality_hom B instB a b p
  dsimp only at hForward hReverse
  dsimp only
  let m0 := ((@concatAssociatorNatIso B instB a b b b).app (p, (nB, nB))).inv
  let m1 := (@concatWhiskerRightFunctor B instB a b b nB).map
    (((@concatRightUnitorNatIso B instB a b).app p).hom ≫ U.hom ≫
      ((@concatLeftUnitorNatIso B instB a b).app gp).inv)
  let m2 := ((@concatAssociatorNatIso B instB a a b b).app (nA, (gp, nB))).hom
  let m3 := (@concatWhiskerLeftFunctor B instB a a b nA).map
    (((@concatRightUnitorNatIso B instB a b).app gp).hom ≫ U.inv ≫
      ((@concatLeftUnitorNatIso B instB a b).app p).inv)
  let m4 := ((@concatAssociatorNatIso B instB a a a b).app (nA, (nA, p))).inv
  let idWord := ((@concatRightUnitorNatIso B instB a b).app p).hom ≫
    ((@concatLeftUnitorNatIso B instB a b).app p).inv
  have hPair := @Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom
    (Paths B) S (Paths B) S _ _ _
    (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB) _ _ p
  change
    ((@Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S
      (@Pseudofunctor.id (Paths B) S)
      (@Pseudofunctor.comp (Paths B) S B instB (Paths B) S
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB))
      (@Pseudofunctor.id (Paths B) S)
      (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB)).naturality p).hom = _
    at hPair
  rw [hForward, hReverse] at hPair
  change
    ((@Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S
      (@Pseudofunctor.id (Paths B) S)
      (@Pseudofunctor.comp (Paths B) S B instB (Paths B) S
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB))
      (@Pseudofunctor.id (Paths B) S)
      (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB)).naturality p).hom =
        m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4 at hPair
  have hId := @Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom
    (Paths B) S (Paths B) S (@Pseudofunctor.id (Paths B) S) _ _ p
  change
    ((@Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S
      (@Pseudofunctor.id (Paths B) S)).naturality p).hom = idWord at hId
  rw [hPair, hId]
  change left0 ≫ (m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4) = idWord ≫ right0
  change left0 ≫ (m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4) = idWord ≫ right0 at hFrame
  exact hFrame

/-- Full naturality for the reverse/forward-to-identity loop modification. -/
private theorem counitLoop_naturality (a b : B) (p : HomCategory a b) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    (@concatWhiskerLeftFunctor B instB a b b
      ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p))).map
        (((@concatRightUnitorNatIso B instB b b).app
          (Path.nil : @HomCategory B instB b b)).hom) ≫
      ((@Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S K).naturality p).hom =
    ((@Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S K F0 K
      (@inverseUnitStrongTrans B instB) (@unitStrongTrans B instB)).naturality p).hom ≫
      (@concatWhiskerRightFunctor B instB a a b
        ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p))).map
          (((@concatRightUnitorNatIso B instB a a).app
            (Path.nil : @HomCategory B instB a a)).hom) := by
  let H : Category.{w} (HomCategory a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let nA : HomCategory a a := Path.nil
  let nB : HomCategory b b := Path.nil
  let rhoA := (@concatRightUnitorNatIso B instB a a).app nA
  let rhoB := (@concatRightUnitorNatIso B instB b b).app nB
  let gp : HomCategory a b := (singletonFunctor a b).obj (pathEval p)
  let U := (@unitIso B instB a b).app p
  let left0 := (@concatWhiskerLeftFunctor B instB a b b gp).map rhoB.hom
  let right0 := (@concatWhiskerRightFunctor B instB a a b gp).map rhoA.hom
  let S := @stringBicategory B instB
  have hFrame := @unitEquivalenceCounitFrame (Paths B) S
    (a : Paths B) (b : Paths B) p gp U
  have hForward := @unitStrongTrans_naturality_hom B instB a b p
  have hReverse := @inverseUnitStrongTrans_naturality_hom B instB a b p
  dsimp only at hForward hReverse
  dsimp only
  let m0 := ((@concatAssociatorNatIso B instB a b b b).app (gp, (nB, nB))).inv
  let m1 := (@concatWhiskerRightFunctor B instB a b b nB).map
    (((@concatRightUnitorNatIso B instB a b).app gp).hom ≫ U.inv ≫
      ((@concatLeftUnitorNatIso B instB a b).app p).inv)
  let m2 := ((@concatAssociatorNatIso B instB a a b b).app (nA, (p, nB))).hom
  let m3 := (@concatWhiskerLeftFunctor B instB a a b nA).map
    (((@concatRightUnitorNatIso B instB a b).app p).hom ≫ U.hom ≫
      ((@concatLeftUnitorNatIso B instB a b).app gp).inv)
  let m4 := ((@concatAssociatorNatIso B instB a a a b).app (nA, (nA, gp))).inv
  let idWord := ((@concatRightUnitorNatIso B instB a b).app gp).hom ≫
    ((@concatLeftUnitorNatIso B instB a b).app gp).inv
  have hPair := @Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom
    (Paths B) S (Paths B) S _ _ _
    (@inverseUnitStrongTrans B instB) (@unitStrongTrans B instB) _ _ p
  change
    ((@Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S
      (@Pseudofunctor.comp (Paths B) S B instB (Paths B) S
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB))
      (@Pseudofunctor.id (Paths B) S)
      (@Pseudofunctor.comp (Paths B) S B instB (Paths B) S
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB))
      (@inverseUnitStrongTrans B instB) (@unitStrongTrans B instB)).naturality p).hom = _
    at hPair
  rw [hReverse, hForward] at hPair
  change
    ((@Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S
      (@Pseudofunctor.comp (Paths B) S B instB (Paths B) S
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB))
      (@Pseudofunctor.id (Paths B) S)
      (@Pseudofunctor.comp (Paths B) S B instB (Paths B) S
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB))
      (@inverseUnitStrongTrans B instB) (@unitStrongTrans B instB)).naturality p).hom =
        m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4 at hPair
  have hId := @Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom
    (Paths B) S (Paths B) S
    (@Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)) _ _ p
  change
    ((@Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S
      (@Pseudofunctor.comp (Paths B) S B instB (Paths B) S
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB))).naturality p).hom =
        idWord at hId
  rw [hPair, hId]
  change left0 ≫ idWord = (m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4) ≫ right0
  change left0 ≫ idWord = m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4 ≫ right0 at hFrame
  have h3 : (m3 ≫ m4) ≫ right0 = m3 ≫ m4 ≫ right0 :=
    H.assoc m3 m4 right0
  have h2 :
      (m2 ≫ m3 ≫ m4) ≫ right0 = m2 ≫ m3 ≫ m4 ≫ right0 :=
    (H.assoc m2 (m3 ≫ m4) right0).trans
      (congrArg (fun z => m2 ≫ z) h3)
  have h1 :
      (m1 ≫ m2 ≫ m3 ≫ m4) ≫ right0 =
        m1 ≫ m2 ≫ m3 ≫ m4 ≫ right0 :=
    (H.assoc m1 (m2 ≫ m3 ≫ m4) right0).trans
      (congrArg (fun z => m1 ≫ z) h2)
  have h0 :
      (m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4) ≫ right0 =
        m0 ≫ m1 ≫ m2 ≫ m3 ≫ m4 ≫ right0 :=
    (H.assoc m0 (m1 ≫ m2 ≫ m3 ≫ m4) right0).trans
      (congrArg (fun z => m0 ≫ z) h1)
  exact hFrame.trans h0.symm

/-- The actual identity-to-forward/reverse loop modification Iso.
Its point components are the inverse original right unitors at empty words. -/
def unitLoopIso :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    @Iso (@Pseudofunctor.StrongTrans (Paths B) S (Paths B) S F0 F0)
      (@Pseudofunctor.StrongTrans.homCategory
        (Paths B) S (Paths B) S F0 F0)
      (@Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S F0)
      (@Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S F0 K F0
        (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB)) := by
  let homCats (a b : B) : Category.{w} (HomCategory a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let pointIsos (a : B) :
      @Iso (HomCategory a a) (homCats a a)
        (Path.nil : HomCategory a a)
        ((Path.nil : HomCategory a a).comp (Path.nil : HomCategory a a)) :=
    ((@concatRightUnitorNatIso B instB a a).app
      (Path.nil : @HomCategory B instB a a)).symm
  letI : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
  exact Pseudofunctor.StrongTrans.isoMk
    (fun a : Paths B => pointIsos (a : B))
    (by
      intro a b p
      exact @unitLoop_naturality B instB (a : B) (b : B) p)

/-- The actual reverse/forward-to-identity loop modification Iso.
The counit components are the unadjusted original right unitors. -/
def counitLoopIso :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    @Iso (@Pseudofunctor.StrongTrans (Paths B) S (Paths B) S K K)
      (@Pseudofunctor.StrongTrans.homCategory
        (Paths B) S (Paths B) S K K)
      (@Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S K F0 K
        (@inverseUnitStrongTrans B instB) (@unitStrongTrans B instB))
      (@Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S K) := by
  let homCats (a b : B) : Category.{w} (HomCategory a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let pointIsos (a : B) :
      @Iso (HomCategory a a) (homCats a a)
        ((Path.nil : HomCategory a a).comp (Path.nil : HomCategory a a))
        (Path.nil : HomCategory a a) :=
    (@concatRightUnitorNatIso B instB a a).app
      (Path.nil : @HomCategory B instB a a)
  letI : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
  exact Pseudofunctor.StrongTrans.isoMk
    (fun a : Paths B => pointIsos (a : B))
    (by
      intro a b p
      exact @counitLoop_naturality B instB (a : B) (b : B) p)

/-- The chosen unit loop's full forward component is the original inverse right unitor. -/
theorem unitLoopIso_hom_app (a : B) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    let eta := @Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S F0
    let theta := @Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S F0 K F0
      (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB)
    let HC := @Pseudofunctor.StrongTrans.homCategory
      (Paths B) S (Paths B) S F0 F0
    @Pseudofunctor.StrongTrans.Modification.app
        (Paths B) S (Paths B) S F0 F0 eta theta
        (@Pseudofunctor.StrongTrans.Hom.as
          (Paths B) S (Paths B) S F0 F0 eta theta
          (@Iso.hom (@Pseudofunctor.StrongTrans (Paths B) S (Paths B) S F0 F0)
            HC eta theta (@unitLoopIso B instB)))
        (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app
        (Path.nil : @HomCategory B instB a a)).inv :=
  rfl

/-- The chosen unit loop's inverse component is the same original right unitor. -/
theorem unitLoopIso_inv_app (a : B) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    let eta := @Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S F0
    let theta := @Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S F0 K F0
      (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB)
    let HC := @Pseudofunctor.StrongTrans.homCategory
      (Paths B) S (Paths B) S F0 F0
    @Pseudofunctor.StrongTrans.Modification.app
        (Paths B) S (Paths B) S F0 F0 theta eta
        (@Pseudofunctor.StrongTrans.Hom.as
          (Paths B) S (Paths B) S F0 F0 theta eta
          (@Iso.inv (@Pseudofunctor.StrongTrans (Paths B) S (Paths B) S F0 F0)
            HC eta theta (@unitLoopIso B instB)))
        (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app
        (Path.nil : @HomCategory B instB a a)).hom :=
  rfl

/-- The counit loop keeps the raw, unadjusted right-unitor component. -/
theorem counitLoopIso_hom_app (a : B) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    let eta := @Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S K F0 K
      (@inverseUnitStrongTrans B instB) (@unitStrongTrans B instB)
    let theta := @Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S K
    let HC := @Pseudofunctor.StrongTrans.homCategory
      (Paths B) S (Paths B) S K K
    @Pseudofunctor.StrongTrans.Modification.app
        (Paths B) S (Paths B) S K K eta theta
        (@Pseudofunctor.StrongTrans.Hom.as
          (Paths B) S (Paths B) S K K eta theta
          (@Iso.hom (@Pseudofunctor.StrongTrans (Paths B) S (Paths B) S K K)
            HC eta theta (@counitLoopIso B instB)))
        (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app
        (Path.nil : @HomCategory B instB a a)).hom :=
  rfl

/-- The inverse counit loop keeps the original inverse right unitor. -/
theorem counitLoopIso_inv_app (a : B) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    let eta := @Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S K F0 K
      (@inverseUnitStrongTrans B instB) (@unitStrongTrans B instB)
    let theta := @Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S K
    let HC := @Pseudofunctor.StrongTrans.homCategory
      (Paths B) S (Paths B) S K K
    @Pseudofunctor.StrongTrans.Modification.app
        (Paths B) S (Paths B) S K K theta eta
        (@Pseudofunctor.StrongTrans.Hom.as
          (Paths B) S (Paths B) S K K theta eta
          (@Iso.inv (@Pseudofunctor.StrongTrans (Paths B) S (Paths B) S K K)
            HC eta theta (@counitLoopIso B instB)))
        (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app
        (Path.nil : @HomCategory B instB a a)).inv :=
  rfl

/-- The actual unit adjoint equivalence, retaining both raw loop isomorphisms.
Its full triangle is proved as modification equality after both naturalities. -/
def unitAdjointEquivalence :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    Bicategory.Equivalence
      (@Pseudofunctor.id (Paths B) S)
      (@Pseudofunctor.comp (Paths B) S B instB (Paths B) S
        (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)) := by
  let S := @stringBicategory B instB
  let identityTriangles (a : B) :=
    @Bicategory.Equivalence.left_triangle_hom (Paths B) S
      (a : Paths B) (a : Paths B)
      (@Bicategory.Equivalence.id (Paths B) S (a : Paths B))
  letI : Bicategory.{w, max u v} (Paths B) := S
  exact {
    hom := @unitStrongTrans B instB
    inv := @inverseUnitStrongTrans B instB
    unit := @unitLoopIso B instB
    counit := @counitLoopIso B instB
    left_triangle := by
      apply Iso.ext
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro a
      exact identityTriangles (a : B)
  }

/-- The chosen forward strong transformation is retained literally. -/
theorem unitAdjointEquivalence_hom :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    (@unitAdjointEquivalence B instB).hom = @unitStrongTrans B instB :=
  rfl

/-- The chosen reverse strong transformation is retained literally. -/
theorem unitAdjointEquivalence_inv :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    (@unitAdjointEquivalence B instB).inv = @inverseUnitStrongTrans B instB :=
  rfl

/-- The actual complete unit loop is retained, with no new choice. -/
theorem unitAdjointEquivalence_unit :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    (@unitAdjointEquivalence B instB).unit = @unitLoopIso B instB :=
  rfl

/-- The actual complete raw counit loop is retained without adjointification. -/
theorem unitAdjointEquivalence_counit :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    (@unitAdjointEquivalence B instB).counit = @counitLoopIso B instB :=
  rfl

/-- The forward adjoint-equivalence component is the actual empty word. -/
theorem unitAdjointEquivalence_hom_app (a : B) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    (@unitAdjointEquivalence B instB).hom.app (a : Paths B) =
      (Path.nil : @HomCategory B instB a a) :=
  rfl

/-- The reverse adjoint-equivalence component is the actual empty word. -/
theorem unitAdjointEquivalence_inv_app (a : B) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    (@unitAdjointEquivalence B instB).inv.app (a : Paths B) =
      (Path.nil : @HomCategory B instB a a) :=
  rfl

/-- The unit's actual modification component is the inverse right unitor. -/
theorem unitAdjointEquivalence_unit_hom_app (a : B) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    let eta := @Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S F0
    let theta := @Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S F0 K F0
      (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB)
    let HC := @Pseudofunctor.StrongTrans.homCategory
      (Paths B) S (Paths B) S F0 F0
    @Pseudofunctor.StrongTrans.Modification.app
        (Paths B) S (Paths B) S F0 F0 eta theta
        (@Pseudofunctor.StrongTrans.Hom.as
          (Paths B) S (Paths B) S F0 F0 eta theta
          (@Iso.hom (@Pseudofunctor.StrongTrans (Paths B) S (Paths B) S F0 F0)
            HC eta theta (@unitAdjointEquivalence B instB).unit))
        (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app
        (Path.nil : @HomCategory B instB a a)).inv :=
  rfl

/-- The counit's actual modification component is the raw right unitor. -/
theorem unitAdjointEquivalence_counit_hom_app (a : B) :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    let eta := @Pseudofunctor.StrongTrans.vcomp (Paths B) S (Paths B) S K F0 K
      (@inverseUnitStrongTrans B instB) (@unitStrongTrans B instB)
    let theta := @Pseudofunctor.StrongTrans.id (Paths B) S (Paths B) S K
    let HC := @Pseudofunctor.StrongTrans.homCategory
      (Paths B) S (Paths B) S K K
    @Pseudofunctor.StrongTrans.Modification.app
        (Paths B) S (Paths B) S K K eta theta
        (@Pseudofunctor.StrongTrans.Hom.as
          (Paths B) S (Paths B) S K K eta theta
          (@Iso.hom (@Pseudofunctor.StrongTrans (Paths B) S (Paths B) S K K)
            HC eta theta (@unitAdjointEquivalence B instB).counit))
        (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app
        (Path.nil : @HomCategory B instB a a)).hom :=
  rfl

/-- The full internal left triangle for the actual, unadjusted loop choices. -/
theorem unitAdjointEquivalence_left_triangle :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    letI : Bicategory (Pseudofunctor (Paths B) (Paths B)) := inferInstance
    @Bicategory.leftZigzagIso (Pseudofunctor (Paths B) (Paths B))
      (inferInstance : Bicategory (Pseudofunctor (Paths B) (Paths B)))
      F0 K (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB)
      (@unitLoopIso B instB) (@counitLoopIso B instB) =
      @Pseudofunctor.StrongTrans.leftUnitor (Paths B) S (Paths B) S F0 K
          (@unitStrongTrans B instB) ≪≫
        (@Pseudofunctor.StrongTrans.rightUnitor (Paths B) S (Paths B) S F0 K
          (@unitStrongTrans B instB)).symm :=
  (@unitAdjointEquivalence B instB).left_triangle

/-- The full internal right triangle derived natively from that same actual value. -/
theorem unitAdjointEquivalence_right_triangle :
    let S := @stringBicategory B instB
    letI : Bicategory.{w, max u v} (Paths B) := S
    let F0 := @Pseudofunctor.id (Paths B) S
    let K := @Pseudofunctor.comp (Paths B) S B instB (Paths B) S
      (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
    letI : Bicategory (Pseudofunctor (Paths B) (Paths B)) := inferInstance
    @Bicategory.rightZigzagIso (Pseudofunctor (Paths B) (Paths B))
      (inferInstance : Bicategory (Pseudofunctor (Paths B) (Paths B)))
      F0 K (@unitStrongTrans B instB) (@inverseUnitStrongTrans B instB)
      (@unitLoopIso B instB) (@counitLoopIso B instB) =
      @Pseudofunctor.StrongTrans.rightUnitor (Paths B) S (Paths B) S K F0
          (@inverseUnitStrongTrans B instB) ≪≫
        (@Pseudofunctor.StrongTrans.leftUnitor (Paths B) S (Paths B) S K F0
          (@inverseUnitStrongTrans B instB)).symm :=
  Bicategory.Equivalence.right_triangle (@unitAdjointEquivalence B instB)

end CategoryTheory.Bicategory.StrictificationHom
