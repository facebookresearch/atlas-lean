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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Naturality
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Unit
public import MathlibExt.CategoryTheory.Bicategory.HorizontalComposition
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Associativity of the chosen inverse compositor

The chosen lifted compositor satisfies the complete native associator equation. The proof
retains the actual κ and transport caps and reflects equality through the original fully
faithful hom functor; it does not assume an inverse pseudofunctor.
-/

open scoped CategoryTheory.Prod

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- The chosen lifted compositor satisfies associativity before it is packaged
into an oplax or pseudofunctor. -/
theorem inversePrelaxMapCompIso_associator (hF : F.IsBiequivalence)
    {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (inversePrelax hF).map₂ (α_ f g h).hom ≫
        (inversePrelaxMapCompIso hF f (g ≫ h)).hom ≫
        (inversePrelax hF).map f ◁
          (inversePrelaxMapCompIso hF g h).hom =
      (inversePrelaxMapCompIso hF (f ≫ g) h).hom ≫
        (inversePrelaxMapCompIso hF f g).hom ▷
          (inversePrelax hF).map h ≫
        (α_ ((inversePrelax hF).map f)
          ((inversePrelax hF).map g)
          ((inversePrelax hF).map h)).hom := by
  let G := inversePrelax hF
  let Wf := (homTransport hF a b).obj f
  let Wg := (homTransport hF b c).obj g
  let Wh := (homTransport hF c d).obj h
  let Wfg := (homTransport hF a c).obj (f ≫ g)
  let Wgh := (homTransport hF b d).obj (g ≫ h)
  let Wα := (homTransport hF a d).map (α_ f g h).hom
  let A := F.map (G.map f)
  let B := F.map (G.map g)
  let C₁ := F.map (G.map h)
  let κf := inversePrelaxMapIso hF f
  let κg := inversePrelaxMapIso hF g
  let κh := inversePrelaxMapIso hF h
  let κfg := inversePrelaxMapIso hF (f ≫ g)
  let κgh := inversePrelaxMapIso hF (g ≫ h)
  let κs := inversePrelaxMapIso hF ((f ≫ g) ≫ h)
  let κt := inversePrelaxMapIso hF (f ≫ (g ≫ h))
  let Ωfg := homTransportMapCompIso hF f g
  let Ωgh := homTransportMapCompIso hF g h
  let ΩL := homTransportMapCompIso hF f (g ≫ h)
  let ΩR := homTransportMapCompIso hF (f ≫ g) h
  let ML := inversePrelaxMapCompImageIso hF f (g ≫ h)
  let Mgh := inversePrelaxMapCompImageIso hF g h
  let MR := inversePrelaxMapCompImageIso hF (f ≫ g) h
  let Mfg := inversePrelaxMapCompImageIso hF f g
  let Ngh := inversePrelaxMapCompIso hF g h
  let Nfg := inversePrelaxMapCompIso hF f g
  let Pfg := F.mapComp (G.map f) (G.map g)
  let Pgh := F.mapComp (G.map g) (G.map h)
  let L := F.mapComp (G.map f) (G.map (g ≫ h))
  let R := F.mapComp (G.map f) (G.map g ≫ G.map h)
  let U := F.mapComp (G.map (f ≫ g)) (G.map h)
  let V := F.mapComp (G.map f ≫ G.map g) (G.map h)
  let commonTail :=
    (κf.inv ▷ (Wg ≫ Wh)) ≫
      (A ◁ (κg.inv ▷ Wh)) ≫
      (A ◁ (B ◁ κh.inv)) ≫
      (A ◁ Pgh.inv) ≫ R.inv
  have hκAssoc :
      F.map₂ (G.map₂ (α_ f g h).hom) ≫ κt.hom =
        κs.hom ≫ Wα := by
    exact inversePrelaxMapIso_naturality hF (α_ f g h).hom
  have hWAssoc := homTransportMapCompIso_associator hF f g h
  change Wα ≫ ΩL.hom ≫ (Wf ◁ Ωgh.hom) =
    ΩR.hom ≫ (Ωfg.hom ▷ Wh) ≫ (α_ Wf Wg Wh).hom at hWAssoc
  let φ := (κf.inv ▷ Wg) ≫ (A ◁ κg.inv)
  have hSwap :
      ((Wf ≫ Wg) ◁ κh.inv) ≫ (φ ▷ C₁) =
        (φ ▷ Wh) ≫ ((A ≫ B) ◁ κh.inv) :=
    Bicategory.whisker_exchange φ κh.inv
  let Oa := F.obj (objPreimage hF a)
  let Ob := F.obj (objPreimage hF b)
  let Oc := F.obj (objPreimage hF c)
  let Od := F.obj (objPreimage hF d)
  let κTriple :
      ((Wf, (Wg, Wh)) :
          (Oa ⟶ Ob) × (Ob ⟶ Oc) × (Oc ⟶ Od)) ⟶
        ((A, (B, C₁)) :
          (Oa ⟶ Ob) × (Ob ⟶ Oc) × (Oc ⟶ Od)) :=
    (κf.inv, (κg.inv, κh.inv))
  have hNat :=
    (Bicategory.horizontalAssociatorNatIso Oa Ob Oc Od).hom.naturality κTriple
  dsimp only [κTriple] at hNat
  simp only [Bicategory.horizontalAssocLeftFunctor,
    Bicategory.horizontalAssocRightFunctor, Functor.comp_map,
    prod.inverseAssociator_map, Functor.prod_map,
    Bicategory.horizontalCompFunctor_obj, Functor.id_obj,
    Bicategory.horizontalAssociatorNatIso_hom_app] at hNat
  have hInner12 :
      (Bicategory.horizontalCompFunctor Oa Ob Oc).map
          (κf.inv ×ₘ κg.inv) =
        (κf.inv ▷ Wg) ≫ (A ◁ κg.inv) :=
    Bicategory.horizontalCompFunctor_map Oa Ob Oc κf.inv κg.inv
  have hInner23 :
      (Bicategory.horizontalCompFunctor Ob Oc Od).map
          (κg.inv ×ₘ κh.inv) =
        (κg.inv ▷ Wh) ≫ (B ◁ κh.inv) :=
    Bicategory.horizontalCompFunctor_map Ob Oc Od κg.inv κh.inv
  have hIdF : (𝟭 (Oa ⟶ Ob)).map κf.inv = κf.inv :=
    Functor.id_map κf.inv
  have hIdH : (𝟭 (Oc ⟶ Od)).map κh.inv = κh.inv :=
    Functor.id_map κh.inv
  have hOuterLeft :
      (Bicategory.horizontalCompFunctor Oa Oc Od).map
          (φ ×ₘ κh.inv) =
        (φ ▷ Wh) ≫ ((A ≫ B) ◁ κh.inv) := by
    exact Bicategory.horizontalCompFunctor_map Oa Oc Od φ κh.inv
  have hOuterRight :
      (Bicategory.horizontalCompFunctor Oa Ob Od).map
          (κf.inv ×ₘ ((κg.inv ▷ Wh) ≫ (B ◁ κh.inv))) =
        (κf.inv ▷ (Wg ≫ Wh)) ≫
          (A ◁ ((κg.inv ▷ Wh) ≫ (B ◁ κh.inv))) :=
    Bicategory.horizontalCompFunctor_map Oa Ob Od κf.inv
      ((κg.inv ▷ Wh) ≫ (B ◁ κh.inv))
  rw [hInner12, hInner23, hIdF, hIdH] at hNat
  -- Replace whole mapped cells in a fixed original-C hom-category, not by
  -- dependent rewriting under the remaining semireducible functor objects.
  let targetHom : Type v₂ := Oa ⟶ Od
  let targetCategory : Category.{w₂} targetHom := inferInstance
  have hRaw :
      (Bicategory.horizontalCompFunctor Oa Oc Od).map
          (((κf.inv ▷ Wg) ≫ (A ◁ κg.inv)) ×ₘ κh.inv) ≫
          (α_ A B C₁).hom =
        (α_ Wf Wg Wh).hom ≫
          (Bicategory.horizontalCompFunctor Oa Ob Od).map
            (κf.inv ×ₘ ((κg.inv ▷ Wh) ≫ (B ◁ κh.inv))) := by
    exact hNat
  have hMapLeft :
      (Bicategory.horizontalCompFunctor Oa Oc Od).map
          (((κf.inv ▷ Wg) ≫ (A ◁ κg.inv)) ×ₘ κh.inv) =
        (φ ▷ Wh) ≫ ((A ≫ B) ◁ κh.inv) := by
    exact hOuterLeft
  have hMapRight :
      (Bicategory.horizontalCompFunctor Oa Ob Od).map
          (κf.inv ×ₘ ((κg.inv ▷ Wh) ≫ (B ◁ κh.inv))) =
        (κf.inv ▷ (Wg ≫ Wh)) ≫
          (A ◁ ((κg.inv ▷ Wh) ≫ (B ◁ κh.inv))) := by
    exact hOuterRight
  have hProjected :
      ((φ ▷ Wh) ≫ ((A ≫ B) ◁ κh.inv)) ≫ (α_ A B C₁).hom =
        (α_ Wf Wg Wh).hom ≫
          ((κf.inv ▷ (Wg ≫ Wh)) ≫
            (A ◁ ((κg.inv ▷ Wh) ≫ (B ◁ κh.inv)))) := by
    exact
      (congrArg (fun z => z ≫ (α_ A B C₁).hom) hMapLeft.symm).trans
        (hRaw.trans
          (congrArg (fun z => (α_ Wf Wg Wh).hom ≫ z) hMapRight))
  have hNat :
      (φ ▷ Wh) ≫ ((A ≫ B) ◁ κh.inv) ≫ (α_ A B C₁).hom =
        (α_ Wf Wg Wh).hom ≫
          (κf.inv ▷ (Wg ≫ Wh)) ≫
          (A ◁ (κg.inv ▷ Wh)) ≫ (A ◁ (B ◁ κh.inv)) := by
    exact
      (@Category.assoc targetHom targetCategory _ _ _ _
        (φ ▷ Wh) ((A ≫ B) ◁ κh.inv) (α_ A B C₁).hom).symm.trans
        (hProjected.trans
          (congrArg
            (fun z => (α_ Wf Wg Wh).hom ≫ (κf.inv ▷ (Wg ≫ Wh)) ≫ z)
            (Bicategory.whiskerLeft_comp A
              (κg.inv ▷ Wh) (B ◁ κh.inv))))
  have hAssocκ :
      ((Wf ≫ Wg) ◁ κh.inv) ≫
          ((κf.inv ▷ Wg) ▷ C₁) ≫
          ((A ◁ κg.inv) ▷ C₁) ≫ (α_ A B C₁).hom =
        (α_ Wf Wg Wh).hom ≫
          (κf.inv ▷ (Wg ≫ Wh)) ≫
          (A ◁ (κg.inv ▷ Wh)) ≫
          (A ◁ (B ◁ κh.inv)) := by
    let x := (Wf ≫ Wg) ◁ κh.inv
    let y := (κf.inv ▷ Wg) ▷ C₁
    let z := (A ◁ κg.inv) ▷ C₁
    let t := (α_ A B C₁).hom
    let φC := φ ▷ C₁
    let φW := φ ▷ Wh
    let r := (A ≫ B) ◁ κh.inv
    have hφ : φC = y ≫ z := by
      dsimp only [φC, φ, y, z]
      exact Bicategory.comp_whiskerRight
        (κf.inv ▷ Wg) (A ◁ κg.inv) C₁
    have hGrouped :
        x ≫ y ≫ z ≫ t = (x ≫ φC) ≫ t := by
      calc
        x ≫ y ≫ z ≫ t = x ≫ ((y ≫ z) ≫ t) :=
          congrArg (fun q => x ≫ q)
            (@Category.assoc targetHom targetCategory _ _ _ _ y z t).symm
        _ = x ≫ (φC ≫ t) :=
          congrArg (fun q => x ≫ (q ≫ t)) hφ.symm
        _ = (x ≫ φC) ≫ t :=
          (@Category.assoc targetHom targetCategory _ _ _ _ x φC t).symm
    have hSwapCtx :
        (x ≫ φC) ≫ t = φW ≫ (r ≫ t) := by
      have hRight := congrArg
        (fun q : ((Wf ≫ Wg) ≫ Wh) ⟶ ((A ≫ B) ≫ C₁) => q ≫ t)
        hSwap
      exact hRight.trans
        (@Category.assoc targetHom targetCategory _ _ _ _ φW r t)
    exact hGrouped.trans (hSwapCtx.trans hNat)
  have hMappedMgh :
      F.map₂ Ngh.hom = Mgh.hom := by
    have hm := inversePrelaxMapCompIso_hom_map hF g h
    change F.map₂ Ngh.hom = Mgh.hom at hm
    exact hm
  have hFLeft := F.map₂_whisker_left (G.map f) Ngh.hom
  change
    F.map₂ (G.map f ◁ Ngh.hom) =
      L.hom ≫ (A ◁ F.map₂ Ngh.hom) ≫ R.inv at hFLeft
  have hExchangeLeft :
      (κf.inv ▷ Wgh) ≫ (A ◁ Ωgh.hom) =
        (Wf ◁ Ωgh.hom) ≫ (κf.inv ▷ (Wg ≫ Wh)) :=
    (Bicategory.whisker_exchange κf.inv Ωgh.hom).symm
  have hLeftCollapsed :
      (κf.inv ▷ Wgh) ≫ (A ◁ κgh.inv) ≫
          L.inv ≫ F.map₂ (G.map f ◁ Ngh.hom) =
        (κf.inv ▷ Wgh) ≫ (A ◁ Ωgh.hom) ≫
          (A ◁ (κg.inv ▷ Wh)) ≫
          (A ◁ (B ◁ κh.inv)) ≫
          (A ◁ Pgh.inv) ≫ R.inv := by
    let x₀ := κf.inv ▷ Wgh
    let kInv := A ◁ κgh.inv
    let lInv := L.inv
    let lHom := L.hom
    let kHom := A ◁ κgh.hom
    let omega := A ◁ Ωgh.hom
    let kg := A ◁ (κg.inv ▷ Wh)
    let kh := A ◁ (B ◁ κh.inv)
    let p := A ◁ Pgh.inv
    let r := R.inv
    let mapped := F.map₂ (G.map f ◁ Ngh.hom)
    let m₀ := κgh.hom
    let m₁ := Ωgh.hom
    let m₂ := κg.inv ▷ Wh
    let m₃ := B ◁ κh.inv
    let m₄ := Pgh.inv
    let mid := omega ≫ kg ≫ kh ≫ p
    let rest := mid ≫ r
    let finalRest := omega ≫ kg ≫ kh ≫ p ≫ r
    have hMap : mapped = lHom ≫ (A ◁ Mgh.hom) ≫ r := by
      dsimp only [mapped, lHom, r]
      exact hFLeft.trans
        (congrArg
          (fun z => L.hom ≫ (A ◁ z) ≫ R.inv) hMappedMgh)
    have hMRaw : Mgh.hom = m₀ ≫ m₁ ≫ m₂ ≫ m₃ ≫ m₄ := by
      dsimp only [m₀, m₁, m₂, m₃, m₄]
      exact inversePrelaxMapCompImageIso_hom hF g h
    have hMContext : A ◁ Mgh.hom =
        A ◁ (m₀ ≫ m₁ ≫ m₂ ≫ m₃ ≫ m₄) :=
      congrArg (fun z => A ◁ z) hMRaw
    have hDistribute :
        A ◁ (m₀ ≫ m₁ ≫ m₂ ≫ m₃ ≫ m₄) =
          kHom ≫ omega ≫ kg ≫ kh ≫ p := by
      calc
        _ = (A ◁ m₀) ≫ (A ◁ (m₁ ≫ m₂ ≫ m₃ ≫ m₄)) :=
          Bicategory.whiskerLeft_comp A m₀ (m₁ ≫ m₂ ≫ m₃ ≫ m₄)
        _ = (A ◁ m₀) ≫
            ((A ◁ m₁) ≫ (A ◁ (m₂ ≫ m₃ ≫ m₄))) :=
          congrArg (fun z => (A ◁ m₀) ≫ z)
            (Bicategory.whiskerLeft_comp A m₁ (m₂ ≫ m₃ ≫ m₄))
        _ = (A ◁ m₀) ≫ ((A ◁ m₁) ≫
            ((A ◁ m₂) ≫ (A ◁ (m₃ ≫ m₄)))) :=
          congrArg (fun z => (A ◁ m₀) ≫ ((A ◁ m₁) ≫ z))
            (Bicategory.whiskerLeft_comp A m₂ (m₃ ≫ m₄))
        _ = (A ◁ m₀) ≫ ((A ◁ m₁) ≫
            ((A ◁ m₂) ≫ ((A ◁ m₃) ≫ (A ◁ m₄)))) :=
          congrArg
            (fun z => (A ◁ m₀) ≫ ((A ◁ m₁) ≫ ((A ◁ m₂) ≫ z)))
            (Bicategory.whiskerLeft_comp A m₃ m₄)
        _ = _ := by
          dsimp only [kHom, omega, kg, kh, p, m₀, m₁, m₂, m₃, m₄]
          rfl
    have hMWhisker : A ◁ Mgh.hom = kHom ≫ omega ≫ kg ≫ kh ≫ p :=
      hMContext.trans hDistribute
    have hTailAssoc : (kHom ≫ mid) ≫ r = kHom ≫ rest := by
      dsimp only [rest]
      exact @Category.assoc targetHom targetCategory _ _ _ _
        kHom mid r
    have hRest : rest = finalRest := by
      dsimp only [rest, finalRest, mid]
      calc
        (omega ≫ (kg ≫ (kh ≫ p))) ≫ r =
            omega ≫ ((kg ≫ (kh ≫ p)) ≫ r) :=
          @Category.assoc targetHom targetCategory _ _ _ _
            omega (kg ≫ (kh ≫ p)) r
        _ = omega ≫ (kg ≫ ((kh ≫ p) ≫ r)) :=
          congrArg (fun z => omega ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              kg (kh ≫ p) r)
        _ = omega ≫ (kg ≫ (kh ≫ (p ≫ r))) :=
          congrArg (fun z => omega ≫ (kg ≫ z))
            (@Category.assoc targetHom targetCategory _ _ _ _ kh p r)
    have hCancelL :
        lInv ≫ (lHom ≫ (kHom ≫ rest)) = kHom ≫ rest := by
      let lObj := A ≫ F.map (G.map (g ≫ h))
      have hAssocL :
          lInv ≫ (lHom ≫ (kHom ≫ rest)) =
            (lInv ≫ lHom) ≫ (kHom ≫ rest) :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          lInv lHom (kHom ≫ rest)).symm
      have hIsoL :
          (lInv ≫ lHom) ≫ (kHom ≫ rest) =
            𝟙 lObj ≫ (kHom ≫ rest) :=
        congrArg
          (fun z : lObj ⟶ lObj => z ≫ (kHom ≫ rest))
          L.inv_hom_id
      have hIdL : 𝟙 lObj ≫ (kHom ≫ rest) = kHom ≫ rest :=
        targetCategory.id_comp (kHom ≫ rest)
      exact hAssocL.trans (hIsoL.trans hIdL)
    have hCancelK : kInv ≫ (kHom ≫ rest) = rest := by
      let kObj := A ≫ Wgh
      have hAssocK :
          kInv ≫ (kHom ≫ rest) = (kInv ≫ kHom) ≫ rest :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          kInv kHom rest).symm
      have hIsoK :
          (kInv ≫ kHom) ≫ rest = 𝟙 kObj ≫ rest :=
        congrArg (fun z : kObj ⟶ kObj => z ≫ rest)
          (Bicategory.whiskerLeft_inv_hom A κgh)
      have hIdK : 𝟙 kObj ≫ rest = rest :=
        targetCategory.id_comp rest
      exact hAssocK.trans (hIsoK.trans hIdK)
    change x₀ ≫ (kInv ≫ (lInv ≫ mapped)) = x₀ ≫ finalRest
    calc
      _ = x₀ ≫ (kInv ≫
          (lInv ≫ (lHom ≫ (A ◁ Mgh.hom) ≫ r))) :=
        congrArg (fun z => x₀ ≫ (kInv ≫ (lInv ≫ z))) hMap
      _ = x₀ ≫ (kInv ≫
          (lInv ≫ (lHom ≫ (kHom ≫ mid) ≫ r))) :=
        congrArg
          (fun z => x₀ ≫ (kInv ≫ (lInv ≫ (lHom ≫ z ≫ r))))
          hMWhisker
      _ = x₀ ≫ (kInv ≫
          (lInv ≫ (lHom ≫ (kHom ≫ rest)))) :=
        congrArg (fun z => x₀ ≫ (kInv ≫ (lInv ≫ (lHom ≫ z))))
          hTailAssoc
      _ = x₀ ≫ (kInv ≫ (kHom ≫ rest)) :=
        congrArg (fun z => x₀ ≫ (kInv ≫ z)) hCancelL
      _ = x₀ ≫ rest := congrArg (fun z => x₀ ≫ z) hCancelK
      _ = x₀ ≫ finalRest := congrArg (fun z => x₀ ≫ z) hRest
  have hLeftTail :
      (κf.inv ▷ Wgh) ≫ (A ◁ κgh.inv) ≫
          L.inv ≫ F.map₂ (G.map f ◁ Ngh.hom) =
        (Wf ◁ Ωgh.hom) ≫ commonTail := by
    let source : Oa ⟶ Od := Wf ≫ Wgh
    let leftMiddle : Oa ⟶ Od := A ≫ Wgh
    let rightMiddle : Oa ⟶ Od := Wf ≫ (Wg ≫ Wh)
    let exchangeTarget : Oa ⟶ Od := A ≫ (Wg ≫ Wh)
    let tail₁ : Oa ⟶ Od := A ≫ (B ≫ Wh)
    let tail₂ : Oa ⟶ Od := A ≫ (B ≫ C₁)
    let tail₃ : Oa ⟶ Od := A ≫ F.map (G.map g ≫ G.map h)
    let target : Oa ⟶ Od := F.map (G.map f ≫ (G.map g ≫ G.map h))
    let x : source ⟶ leftMiddle := κf.inv ▷ Wgh
    let y : leftMiddle ⟶ exchangeTarget := A ◁ Ωgh.hom
    let x' : source ⟶ rightMiddle := Wf ◁ Ωgh.hom
    let y' : rightMiddle ⟶ exchangeTarget :=
      κf.inv ▷ (Wg ≫ Wh)
    let z₁ : exchangeTarget ⟶ tail₁ := A ◁ (κg.inv ▷ Wh)
    let z₂ : tail₁ ⟶ tail₂ := A ◁ (B ◁ κh.inv)
    let z₃ : tail₂ ⟶ tail₃ := A ◁ Pgh.inv
    let z₄ : tail₃ ⟶ target := R.inv
    let tail : exchangeTarget ⟶ target := z₁ ≫ z₂ ≫ z₃ ≫ z₄
    have hCollapsed :
        (κf.inv ▷ Wgh) ≫ (A ◁ κgh.inv) ≫
            L.inv ≫ F.map₂ (G.map f ◁ Ngh.hom) =
          x ≫ (y ≫ tail) := by
      dsimp only [x, y, tail, z₁, z₂, z₃, z₄]
      exact hLeftCollapsed
    have hExchange : x ≫ y = x' ≫ y' := by
      dsimp only [x, y, x', y']
      exact hExchangeLeft
    have hRegroupLeft :
        x ≫ (y ≫ tail) = (x ≫ y) ≫ tail :=
      (@Category.assoc targetHom targetCategory _ _ _ _ x y tail).symm
    have hExchangeContext :
        (x ≫ y) ≫ tail = (x' ≫ y') ≫ tail :=
      congrArg (fun q : source ⟶ exchangeTarget => q ≫ tail) hExchange
    have hRegroupRight :
        (x' ≫ y') ≫ tail = x' ≫ (y' ≫ tail) :=
      @Category.assoc targetHom targetCategory _ _ _ _ x' y' tail
    have hCommonTail : y' ≫ tail = commonTail := by
      dsimp only [y', tail, z₁, z₂, z₃, z₄, commonTail]
      rfl
    have hCommonContext : x' ≫ (y' ≫ tail) = x' ≫ commonTail := by
      let applyLeft : (rightMiddle ⟶ target) → (source ⟶ target) :=
        fun q => x' ≫ q
      exact congrArg applyLeft hCommonTail
    have hFinish : x' ≫ commonTail =
        (Wf ◁ Ωgh.hom) ≫ commonTail := rfl
    exact hCollapsed.trans
      (hRegroupLeft.trans
        (hExchangeContext.trans
          (hRegroupRight.trans (hCommonContext.trans hFinish))))
  have hMappedMfg :
      F.map₂ Nfg.hom = Mfg.hom := by
    have hm := inversePrelaxMapCompIso_hom_map hF f g
    change F.map₂ Nfg.hom = Mfg.hom at hm
    exact hm
  have hFRight := F.map₂_whisker_right Nfg.hom (G.map h)
  change
    F.map₂ (Nfg.hom ▷ G.map h) =
      U.hom ≫ (F.map₂ Nfg.hom ▷ C₁) ≫ V.inv at hFRight
  have hFAssoc := F.map₂_associator (G.map f) (G.map g) (G.map h)
  change
    F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
      V.hom ≫ (Pfg.hom ▷ C₁) ≫ (α_ A B C₁).hom ≫
        (A ◁ Pgh.inv) ≫ R.inv at hFAssoc
  have hExchangeκ :
      (F.map (G.map (f ≫ g)) ◁ κh.inv) ≫
          (κfg.hom ▷ C₁) =
        (κfg.hom ▷ Wh) ≫ (Wfg ◁ κh.inv) :=
    Bicategory.whisker_exchange κfg.hom κh.inv
  have hExchangeΩ :
      (Wfg ◁ κh.inv) ≫ (Ωfg.hom ▷ C₁) =
        (Ωfg.hom ▷ Wh) ≫ ((Wf ≫ Wg) ◁ κh.inv) :=
    Bicategory.whisker_exchange Ωfg.hom κh.inv
  have hRightCollapsed :
      (κfg.inv ▷ Wh) ≫
          (F.map (G.map (f ≫ g)) ◁ κh.inv) ≫
          U.inv ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
          F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
        (Ωfg.hom ▷ Wh) ≫
          ((Wf ≫ Wg) ◁ κh.inv) ≫
          ((κf.inv ▷ Wg) ▷ C₁) ≫
          ((A ◁ κg.inv) ▷ C₁) ≫
          (α_ A B C₁).hom ≫
          (A ◁ Pgh.inv) ≫ R.inv := by
    let source : Oa ⟶ Od := Wfg ≫ Wh
    let nSrc : Oa ⟶ Oc := F.map (G.map (f ≫ g))
    let nTgt : Oa ⟶ Oc := F.map (G.map f ≫ G.map g)
    let splitSrc : Oa ⟶ Od := nSrc ≫ C₁
    let splitMid : Oa ⟶ Od := nTgt ≫ C₁
    let tripleSrc : Oa ⟶ Od :=
      F.map (G.map (f ≫ g) ≫ G.map h)
    let tripleMid : Oa ⟶ Od :=
      F.map ((G.map f ≫ G.map g) ≫ G.map h)
    let pairObj : Oa ⟶ Od := (A ≫ B) ≫ C₁
    let assocObj : Oa ⟶ Od := A ≫ (B ≫ C₁)
    let pghObj : Oa ⟶ Od := A ≫ F.map (G.map g ≫ G.map h)
    let target : Oa ⟶ Od :=
      F.map (G.map f ≫ (G.map g ≫ G.map h))
    let kMiddle : Oa ⟶ Od := nSrc ≫ Wh
    let kInv : source ⟶ kMiddle := κfg.inv ▷ Wh
    let khInv : kMiddle ⟶ splitSrc := nSrc ◁ κh.inv
    let uInv : splitSrc ⟶ tripleSrc := U.inv
    let uHom : tripleSrc ⟶ splitSrc := U.hom
    let mappedRight : tripleSrc ⟶ tripleMid :=
      F.map₂ (Nfg.hom ▷ G.map h)
    let mappedAssoc : tripleMid ⟶ target :=
      F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom
    let nMapR : splitSrc ⟶ splitMid :=
      F.map₂ Nfg.hom ▷ C₁
    let mfgR : splitSrc ⟶ splitMid := Mfg.hom ▷ C₁
    let vInv : splitMid ⟶ tripleMid := V.inv
    let vHom : tripleMid ⟶ splitMid := V.hom
    let pHom : splitMid ⟶ pairObj := Pfg.hom ▷ C₁
    let assocCell : pairObj ⟶ assocObj := (α_ A B C₁).hom
    let pghInv : assocObj ⟶ pghObj := A ◁ Pgh.inv
    let rInv : pghObj ⟶ target := R.inv
    let assocTail : pairObj ⟶ target :=
      assocCell ≫ pghInv ≫ rInv
    let postV : splitMid ⟶ target := pHom ≫ assocTail
    have hFRightWord :
        mappedRight = uHom ≫ nMapR ≫ vInv := by
      dsimp only [mappedRight, uHom, nMapR, vInv]
      exact hFRight
    have hNMap : nMapR = mfgR := by
      dsimp only [nMapR, mfgR]
      exact congrArg (fun z => z ▷ C₁) hMappedMfg
    have hAssocWord : mappedAssoc = vHom ≫ postV := by
      dsimp only [mappedAssoc, vHom, postV, pHom, assocTail,
        assocCell, pghInv, rInv]
      exact hFAssoc
    have hStart :
        (κfg.inv ▷ Wh) ≫
            (F.map (G.map (f ≫ g)) ◁ κh.inv) ≫
            U.inv ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
            F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
          kInv ≫ (khInv ≫ (uInv ≫ (mappedRight ≫ mappedAssoc))) := by
      dsimp only [kInv, khInv, nSrc, uInv, mappedRight, mappedAssoc]
      rfl
    have hExpandRight :
        kInv ≫ (khInv ≫ (uInv ≫ (mappedRight ≫ mappedAssoc))) =
          kInv ≫ (khInv ≫ (uInv ≫
            ((uHom ≫ (nMapR ≫ vInv)) ≫ mappedAssoc))) :=
      congrArg
        (fun z : tripleSrc ⟶ tripleMid =>
          kInv ≫ (khInv ≫ (uInv ≫ (z ≫ mappedAssoc))))
        hFRightWord
    have hExpandMap :
        kInv ≫ (khInv ≫ (uInv ≫
            ((uHom ≫ (nMapR ≫ vInv)) ≫ mappedAssoc))) =
          kInv ≫ (khInv ≫ (uInv ≫
            ((uHom ≫ (mfgR ≫ vInv)) ≫ mappedAssoc))) :=
      congrArg
        (fun z : splitSrc ⟶ splitMid =>
          kInv ≫ (khInv ≫ (uInv ≫
            ((uHom ≫ (z ≫ vInv)) ≫ mappedAssoc))))
        hNMap
    have hExpandAssoc :
        kInv ≫ (khInv ≫ (uInv ≫
            ((uHom ≫ (mfgR ≫ vInv)) ≫ mappedAssoc))) =
          kInv ≫ (khInv ≫ (uInv ≫
            ((uHom ≫ (mfgR ≫ vInv)) ≫ (vHom ≫ postV)))) :=
      congrArg
        (fun z : tripleMid ⟶ target =>
          kInv ≫ (khInv ≫ (uInv ≫
            ((uHom ≫ (mfgR ≫ vInv)) ≫ z))))
        hAssocWord
    have hSubstitute := hStart.trans
      (hExpandRight.trans (hExpandMap.trans hExpandAssoc))
    have hCancelV : vInv ≫ (vHom ≫ postV) = postV := by
      have hAssoc :
          vInv ≫ (vHom ≫ postV) = (vInv ≫ vHom) ≫ postV :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          vInv vHom postV).symm
      have hIso : (vInv ≫ vHom) ≫ postV = 𝟙 splitMid ≫ postV :=
        congrArg (fun z : splitMid ⟶ splitMid => z ≫ postV)
          V.inv_hom_id
      have hId : 𝟙 splitMid ≫ postV = postV :=
        targetCategory.id_comp postV
      exact hAssoc.trans (hIso.trans hId)
    let restU : splitSrc ⟶ target := mfgR ≫ postV
    have hCancelU : uInv ≫ (uHom ≫ restU) = restU := by
      have hAssoc :
          uInv ≫ (uHom ≫ restU) = (uInv ≫ uHom) ≫ restU :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          uInv uHom restU).symm
      have hIso : (uInv ≫ uHom) ≫ restU = 𝟙 splitSrc ≫ restU :=
        congrArg (fun z : splitSrc ⟶ splitSrc => z ≫ restU)
          U.inv_hom_id
      have hId : 𝟙 splitSrc ≫ restU = restU :=
        targetCategory.id_comp restU
      exact hAssoc.trans (hIso.trans hId)
    have hCoreUV :
        uInv ≫ ((uHom ≫ (mfgR ≫ vInv)) ≫ (vHom ≫ postV)) =
          restU := by
      calc
        _ = uInv ≫
            (uHom ≫ ((mfgR ≫ vInv) ≫ (vHom ≫ postV))) :=
          congrArg (fun z => uInv ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              uHom (mfgR ≫ vInv) (vHom ≫ postV))
        _ = uInv ≫
            (uHom ≫ (mfgR ≫ (vInv ≫ (vHom ≫ postV)))) :=
          congrArg (fun z => uInv ≫ (uHom ≫ z))
            (@Category.assoc targetHom targetCategory _ _ _ _
              mfgR vInv (vHom ≫ postV))
        _ = uInv ≫ (uHom ≫ (mfgR ≫ postV)) :=
          congrArg (fun z => uInv ≫ (uHom ≫ (mfgR ≫ z)))
            hCancelV
        _ = _ := hCancelU
    have hAfterUV :
        (κfg.inv ▷ Wh) ≫
            (F.map (G.map (f ≫ g)) ◁ κh.inv) ≫
            U.inv ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
            F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
          kInv ≫ (khInv ≫ restU) :=
      hSubstitute.trans
        (congrArg (fun z : splitSrc ⟶ target => kInv ≫ (khInv ≫ z))
          hCoreUV)
    let c₀ := κfg.hom
    let c₁ := Ωfg.hom
    let c₂ := κf.inv ▷ Wg
    let c₃ := A ◁ κg.inv
    let c₄ := Pfg.inv
    let m₀ : splitSrc ⟶ Wfg ≫ C₁ := c₀ ▷ C₁
    let m₁ : (Wfg ≫ C₁) ⟶ (Wf ≫ Wg) ≫ C₁ := c₁ ▷ C₁
    let m₂ : ((Wf ≫ Wg) ≫ C₁) ⟶ (A ≫ Wg) ≫ C₁ := c₂ ▷ C₁
    let m₃ : ((A ≫ Wg) ≫ C₁) ⟶ pairObj := c₃ ▷ C₁
    let pInv : pairObj ⟶ splitMid := c₄ ▷ C₁
    have hMRaw : Mfg.hom = c₀ ≫ c₁ ≫ c₂ ≫ c₃ ≫ c₄ := by
      dsimp only [c₀, c₁, c₂, c₃, c₄]
      exact inversePrelaxMapCompImageIso_hom hF f g
    have hMWhiskerRaw :
        mfgR = (c₀ ≫ c₁ ≫ c₂ ≫ c₃ ≫ c₄) ▷ C₁ := by
      dsimp only [mfgR]
      exact congrArg (fun z => z ▷ C₁) hMRaw
    have hDistribute :
        (c₀ ≫ c₁ ≫ c₂ ≫ c₃ ≫ c₄) ▷ C₁ =
          m₀ ≫ m₁ ≫ m₂ ≫ m₃ ≫ pInv := by
      let e₀ := Bicategory.comp_whiskerRight c₀ (c₁ ≫ c₂ ≫ c₃ ≫ c₄) C₁
      let e₁ := congrArg (fun z => (c₀ ▷ C₁) ≫ z)
        (Bicategory.comp_whiskerRight c₁ (c₂ ≫ c₃ ≫ c₄) C₁)
      let e₂ := congrArg (fun z => (c₀ ▷ C₁) ≫ ((c₁ ▷ C₁) ≫ z))
        (Bicategory.comp_whiskerRight c₂ (c₃ ≫ c₄) C₁)
      let e₃ := congrArg
        (fun z => (c₀ ▷ C₁) ≫ ((c₁ ▷ C₁) ≫ ((c₂ ▷ C₁) ≫ z)))
        (Bicategory.comp_whiskerRight c₃ c₄ C₁)
      have hProjected :
          (c₀ ▷ C₁) ≫ ((c₁ ▷ C₁) ≫
            ((c₂ ▷ C₁) ≫ ((c₃ ▷ C₁) ≫ (c₄ ▷ C₁)))) =
            m₀ ≫ m₁ ≫ m₂ ≫ m₃ ≫ pInv := rfl
      exact e₀.trans (e₁.trans (e₂.trans (e₃.trans hProjected)))
    have hMWord : mfgR = m₀ ≫ m₁ ≫ m₂ ≫ m₃ ≫ pInv :=
      hMWhiskerRaw.trans hDistribute
    have hPairP : pInv ≫ pHom = 𝟙 pairObj := by
      calc
        _ = (Pfg.inv ≫ Pfg.hom) ▷ C₁ :=
          (Bicategory.comp_whiskerRight Pfg.inv Pfg.hom C₁).symm
        _ = (𝟙 (A ≫ B)) ▷ C₁ :=
          congrArg (fun z => z ▷ C₁) Pfg.inv_hom_id
        _ = _ := Bicategory.id_whiskerRight (A ≫ B) C₁
    have hCancelP : pInv ≫ postV = assocTail := by
      have hAssoc :
          pInv ≫ postV = (pInv ≫ pHom) ≫ assocTail := by
        dsimp only [postV]
        exact (@Category.assoc targetHom targetCategory _ _ _ _
          pInv pHom assocTail).symm
      have hPair : (pInv ≫ pHom) ≫ assocTail =
          𝟙 pairObj ≫ assocTail :=
        congrArg (fun z : pairObj ⟶ pairObj => z ≫ assocTail) hPairP
      have hId : 𝟙 pairObj ≫ assocTail = assocTail :=
        targetCategory.id_comp assocTail
      exact hAssoc.trans (hPair.trans hId)
    have hAssocM :
        (m₀ ≫ (m₁ ≫ (m₂ ≫ (m₃ ≫ pInv)))) ≫ postV =
          m₀ ≫ (m₁ ≫ (m₂ ≫ (m₃ ≫ (pInv ≫ postV)))) := by
      calc
        _ = m₀ ≫ ((m₁ ≫ (m₂ ≫ (m₃ ≫ pInv))) ≫ postV) :=
          @Category.assoc targetHom targetCategory _ _ _ _
            m₀ (m₁ ≫ (m₂ ≫ (m₃ ≫ pInv))) postV
        _ = m₀ ≫ (m₁ ≫ ((m₂ ≫ (m₃ ≫ pInv)) ≫ postV)) :=
          congrArg (fun z => m₀ ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              m₁ (m₂ ≫ (m₃ ≫ pInv)) postV)
        _ = m₀ ≫ (m₁ ≫ (m₂ ≫ ((m₃ ≫ pInv) ≫ postV))) :=
          congrArg (fun z => m₀ ≫ (m₁ ≫ z))
            (@Category.assoc targetHom targetCategory _ _ _ _
              m₂ (m₃ ≫ pInv) postV)
        _ = _ :=
          congrArg (fun z => m₀ ≫ (m₁ ≫ (m₂ ≫ z)))
            (@Category.assoc targetHom targetCategory _ _ _ _
              m₃ pInv postV)
    have hMContext :
        mfgR ≫ postV =
          m₀ ≫ (m₁ ≫ (m₂ ≫ (m₃ ≫ assocTail))) := by
      calc
        _ = (m₀ ≫ (m₁ ≫ (m₂ ≫ (m₃ ≫ pInv)))) ≫ postV :=
          congrArg (fun z : splitSrc ⟶ splitMid => z ≫ postV) hMWord
        _ = m₀ ≫ (m₁ ≫ (m₂ ≫ (m₃ ≫ (pInv ≫ postV)))) :=
          hAssocM
        _ = _ :=
          congrArg (fun z => m₀ ≫ (m₁ ≫ (m₂ ≫ (m₃ ≫ z))))
            hCancelP
    have hAfterCaps :
        (κfg.inv ▷ Wh) ≫
            (F.map (G.map (f ≫ g)) ◁ κh.inv) ≫
            U.inv ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
            F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
          kInv ≫ (khInv ≫
            (m₀ ≫ (m₁ ≫ (m₂ ≫ (m₃ ≫ assocTail))))) :=
      hAfterUV.trans
        (congrArg (fun z : splitSrc ⟶ target => kInv ≫ (khInv ≫ z))
          hMContext)
    let tailAfterOmega : ((Wf ≫ Wg) ≫ C₁) ⟶ target :=
      m₂ ≫ m₃ ≫ assocTail
    let restM : (Wfg ≫ C₁) ⟶ target := m₁ ≫ tailAfterOmega
    let kHomWh : kMiddle ⟶ source := κfg.hom ▷ Wh
    let omegaK : source ⟶ Wfg ≫ C₁ := Wfg ◁ κh.inv
    let omegaWh : source ⟶ (Wf ≫ Wg) ≫ Wh := Ωfg.hom ▷ Wh
    let omegaTarget : ((Wf ≫ Wg) ≫ Wh) ⟶ (Wf ≫ Wg) ≫ C₁ :=
      (Wf ≫ Wg) ◁ κh.inv
    have hReduced :
        (κfg.inv ▷ Wh) ≫
            (F.map (G.map (f ≫ g)) ◁ κh.inv) ≫
            U.inv ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
            F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
          kInv ≫ (khInv ≫ (m₀ ≫ restM)) := by
      dsimp only [restM, tailAfterOmega]
      exact hAfterCaps
    have hExchangeK : khInv ≫ m₀ = kHomWh ≫ omegaK := by
      dsimp only [khInv, m₀, c₀, nSrc, kHomWh, omegaK]
      exact hExchangeκ
    have hInnerK :
        khInv ≫ (m₀ ≫ restM) =
          kHomWh ≫ (omegaK ≫ restM) := by
      calc
        _ = (khInv ≫ m₀) ≫ restM :=
          (@Category.assoc targetHom targetCategory _ _ _ _
            khInv m₀ restM).symm
        _ = (kHomWh ≫ omegaK) ≫ restM :=
          congrArg (fun z : kMiddle ⟶ Wfg ≫ C₁ => z ≫ restM)
            hExchangeK
        _ = _ :=
          @Category.assoc targetHom targetCategory _ _ _ _
            kHomWh omegaK restM
    have hPairK : kInv ≫ kHomWh = 𝟙 source := by
      calc
        _ = (κfg.inv ≫ κfg.hom) ▷ Wh :=
          (Bicategory.comp_whiskerRight κfg.inv κfg.hom Wh).symm
        _ = (𝟙 Wfg) ▷ Wh :=
          congrArg (fun z => z ▷ Wh) κfg.inv_hom_id
        _ = _ := Bicategory.id_whiskerRight Wfg Wh
    have hCancelK :
        kInv ≫ (kHomWh ≫ (omegaK ≫ restM)) =
          omegaK ≫ restM := by
      have hAssoc :
          kInv ≫ (kHomWh ≫ (omegaK ≫ restM)) =
            (kInv ≫ kHomWh) ≫ (omegaK ≫ restM) :=
        (@Category.assoc targetHom targetCategory _ _ _ _
          kInv kHomWh (omegaK ≫ restM)).symm
      have hPair :
          (kInv ≫ kHomWh) ≫ (omegaK ≫ restM) =
            𝟙 source ≫ (omegaK ≫ restM) :=
        congrArg (fun z : source ⟶ source => z ≫ (omegaK ≫ restM))
          hPairK
      have hId : 𝟙 source ≫ (omegaK ≫ restM) = omegaK ≫ restM :=
        targetCategory.id_comp (omegaK ≫ restM)
      exact hAssoc.trans (hPair.trans hId)
    have hAfterK :
        (κfg.inv ▷ Wh) ≫
            (F.map (G.map (f ≫ g)) ◁ κh.inv) ≫
            U.inv ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
            F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
          omegaK ≫ restM :=
      hReduced.trans
        ((congrArg (fun z : kMiddle ⟶ target => kInv ≫ z) hInnerK).trans
          hCancelK)
    have hExchangeO : omegaK ≫ m₁ = omegaWh ≫ omegaTarget := by
      dsimp only [omegaK, m₁, c₁, omegaWh, omegaTarget]
      exact hExchangeΩ
    have hOmegaContext :
        omegaK ≫ restM =
          omegaWh ≫ (omegaTarget ≫ tailAfterOmega) := by
      dsimp only [restM]
      calc
        _ = (omegaK ≫ m₁) ≫ tailAfterOmega :=
          (@Category.assoc targetHom targetCategory _ _ _ _
            omegaK m₁ tailAfterOmega).symm
        _ = (omegaWh ≫ omegaTarget) ≫ tailAfterOmega :=
          congrArg
            (fun z : source ⟶ (Wf ≫ Wg) ≫ C₁ =>
              z ≫ tailAfterOmega)
            hExchangeO
        _ = _ :=
          @Category.assoc targetHom targetCategory _ _ _ _
            omegaWh omegaTarget tailAfterOmega
    have hFinish :
        omegaWh ≫ (omegaTarget ≫ tailAfterOmega) =
          (Ωfg.hom ▷ Wh) ≫
            ((Wf ≫ Wg) ◁ κh.inv) ≫
            ((κf.inv ▷ Wg) ▷ C₁) ≫
            ((A ◁ κg.inv) ▷ C₁) ≫
            (α_ A B C₁).hom ≫
            (A ◁ Pgh.inv) ≫ R.inv := by
      dsimp only [omegaWh, omegaTarget, tailAfterOmega, m₂, m₃,
        c₂, c₃, assocTail, assocCell, pghInv, rInv]
      rfl
    exact hAfterK.trans (hOmegaContext.trans hFinish)
  have hRightTail :
      (κfg.inv ▷ Wh) ≫
          (F.map (G.map (f ≫ g)) ◁ κh.inv) ≫
          U.inv ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
          F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
        (Ωfg.hom ▷ Wh) ≫
          (α_ Wf Wg Wh).hom ≫ commonTail := by
    let source : Oa ⟶ Od := Wfg ≫ Wh
    let blockSource : Oa ⟶ Od := (Wf ≫ Wg) ≫ Wh
    let blockTarget : Oa ⟶ Od := A ≫ (B ≫ C₁)
    let suffixTarget : Oa ⟶ Od :=
      F.map (G.map f ≫ (G.map g ≫ G.map h))
    let leftFrame : source ⟶ blockSource := Ωfg.hom ▷ Wh
    let l₀ : blockSource ⟶ (Wf ≫ Wg) ≫ C₁ :=
      (Wf ≫ Wg) ◁ κh.inv
    let l₁ : ((Wf ≫ Wg) ≫ C₁) ⟶ (A ≫ Wg) ≫ C₁ :=
      (κf.inv ▷ Wg) ▷ C₁
    let l₂ : ((A ≫ Wg) ≫ C₁) ⟶ (A ≫ B) ≫ C₁ :=
      (A ◁ κg.inv) ▷ C₁
    let l₃ : ((A ≫ B) ≫ C₁) ⟶ blockTarget :=
      (α_ A B C₁).hom
    let r₀ : blockSource ⟶ Wf ≫ (Wg ≫ Wh) :=
      (α_ Wf Wg Wh).hom
    let r₁ : (Wf ≫ (Wg ≫ Wh)) ⟶ A ≫ (Wg ≫ Wh) :=
      κf.inv ▷ (Wg ≫ Wh)
    let r₂ : (A ≫ (Wg ≫ Wh)) ⟶ A ≫ (B ≫ Wh) :=
      A ◁ (κg.inv ▷ Wh)
    let r₃ : (A ≫ (B ≫ Wh)) ⟶ blockTarget :=
      A ◁ (B ◁ κh.inv)
    let s₀ : blockTarget ⟶ A ≫ F.map (G.map g ≫ G.map h) :=
      A ◁ Pgh.inv
    let s₁ : (A ≫ F.map (G.map g ≫ G.map h)) ⟶ suffixTarget :=
      R.inv
    let blockL : blockSource ⟶ blockTarget :=
      l₀ ≫ l₁ ≫ l₂ ≫ l₃
    let blockR : blockSource ⟶ blockTarget :=
      r₀ ≫ r₁ ≫ r₂ ≫ r₃
    let suffix : blockTarget ⟶ suffixTarget := s₀ ≫ s₁
    have hCollapsed :
        (κfg.inv ▷ Wh) ≫
            (F.map (G.map (f ≫ g)) ◁ κh.inv) ≫
            U.inv ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
            F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
          leftFrame ≫
            (l₀ ≫ (l₁ ≫ (l₂ ≫ (l₃ ≫ suffix)))) := by
      dsimp only [leftFrame, l₀, l₁, l₂, l₃, suffix, s₀, s₁]
      exact hRightCollapsed
    have hBlockSuffixLeft :
        l₀ ≫ (l₁ ≫ (l₂ ≫ (l₃ ≫ suffix))) =
          blockL ≫ suffix := by
      calc
        _ = l₀ ≫
            (l₁ ≫ ((l₂ ≫ l₃) ≫ suffix)) :=
          congrArg (fun z => l₀ ≫ (l₁ ≫ z))
            (@Category.assoc targetHom targetCategory _ _ _ _
              l₂ l₃ suffix).symm
        _ = l₀ ≫
            ((l₁ ≫ (l₂ ≫ l₃)) ≫ suffix) :=
          congrArg (fun z => l₀ ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              l₁ (l₂ ≫ l₃) suffix).symm
        _ = (l₀ ≫ (l₁ ≫ (l₂ ≫ l₃))) ≫ suffix :=
          (@Category.assoc targetHom targetCategory _ _ _ _
            l₀ (l₁ ≫ (l₂ ≫ l₃)) suffix).symm
        _ = _ := rfl
    have hFrameLeft :
        leftFrame ≫ (l₀ ≫ (l₁ ≫ (l₂ ≫ (l₃ ≫ suffix)))) =
          leftFrame ≫ (blockL ≫ suffix) :=
      congrArg (fun z : blockSource ⟶ suffixTarget => leftFrame ≫ z)
        hBlockSuffixLeft
    have hAssocTyped : blockL = blockR := by
      dsimp only [blockL, blockR, l₀, l₁, l₂, l₃,
        r₀, r₁, r₂, r₃]
      exact hAssocκ
    have hAssocContext :
        leftFrame ≫ (blockL ≫ suffix) =
          leftFrame ≫ (blockR ≫ suffix) :=
      congrArg
        (fun z : blockSource ⟶ blockTarget =>
          leftFrame ≫ (z ≫ suffix))
        hAssocTyped
    let restR : (Wf ≫ (Wg ≫ Wh)) ⟶ blockTarget :=
      r₁ ≫ r₂ ≫ r₃
    have hRestSuffix :
        restR ≫ suffix =
          r₁ ≫ (r₂ ≫ (r₃ ≫ (s₀ ≫ s₁))) := by
      calc
        _ = r₁ ≫ ((r₂ ≫ r₃) ≫ suffix) :=
          @Category.assoc targetHom targetCategory _ _ _ _
            r₁ (r₂ ≫ r₃) suffix
        _ = r₁ ≫ (r₂ ≫ (r₃ ≫ suffix)) :=
          congrArg (fun z => r₁ ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              r₂ r₃ suffix)
        _ = _ := rfl
    have hBlockSuffixRight :
        blockR ≫ suffix = r₀ ≫ commonTail := by
      calc
        _ = r₀ ≫ (restR ≫ suffix) := by
          dsimp only [blockR, restR]
          exact @Category.assoc targetHom targetCategory _ _ _ _
            r₀ (r₁ ≫ r₂ ≫ r₃) suffix
        _ = r₀ ≫
            (r₁ ≫ (r₂ ≫ (r₃ ≫ (s₀ ≫ s₁)))) :=
          congrArg (fun z => r₀ ≫ z) hRestSuffix
        _ = _ := rfl
    have hFrameRight :
        leftFrame ≫ (blockR ≫ suffix) =
          leftFrame ≫ (r₀ ≫ commonTail) :=
      congrArg (fun z : blockSource ⟶ suffixTarget => leftFrame ≫ z)
        hBlockSuffixRight
    have hFinish :
        leftFrame ≫ (r₀ ≫ commonTail) =
          (Ωfg.hom ▷ Wh) ≫ (α_ Wf Wg Wh).hom ≫ commonTail := rfl
    exact hCollapsed.trans
      (hFrameLeft.trans
        (hAssocContext.trans (hFrameRight.trans hFinish)))
  have hLeft :
      F.map₂ (G.map₂ (α_ f g h).hom) ≫ ML.hom ≫
          F.map₂ (G.map f ◁ Ngh.hom) =
        κs.hom ≫ ΩR.hom ≫ (Ωfg.hom ▷ Wh) ≫
          (α_ Wf Wg Wh).hom ≫ commonTail := by
    let startObj : Oa ⟶ Od := F.map (G.map ((f ≫ g) ≫ h))
    let afterAlpha : Oa ⟶ Od := F.map (G.map (f ≫ (g ≫ h)))
    let afterML : Oa ⟶ Od := F.map (G.map f ≫ G.map (g ≫ h))
    let transportSource : Oa ⟶ Od :=
      (homTransport hF a d).obj ((f ≫ g) ≫ h)
    let transportTarget : Oa ⟶ Od :=
      (homTransport hF a d).obj (f ≫ (g ≫ h))
    let omegaLTarget : Oa ⟶ Od := Wf ≫ Wgh
    let assocTarget : Oa ⟶ Od := Wf ≫ (Wg ≫ Wh)
    let finalObj : Oa ⟶ Od :=
      F.map (G.map f ≫ (G.map g ≫ G.map h))
    let mapAlpha : startObj ⟶ afterAlpha :=
      F.map₂ (G.map₂ (α_ f g h).hom)
    let ml : afterAlpha ⟶ afterML := ML.hom
    let mapLeft : afterML ⟶ finalObj :=
      F.map₂ (G.map f ◁ Ngh.hom)
    let kT : afterAlpha ⟶ transportTarget := κt.hom
    let kS : startObj ⟶ transportSource := κs.hom
    let wAlpha : transportSource ⟶ transportTarget := Wα
    let omegaL : transportTarget ⟶ omegaLTarget := ΩL.hom
    let x₀ : omegaLTarget ⟶ A ≫ Wgh := κf.inv ▷ Wgh
    let x₁ : (A ≫ Wgh) ⟶ A ≫ F.map (G.map (g ≫ h)) :=
      A ◁ κgh.inv
    let lInv : (A ≫ F.map (G.map (g ≫ h))) ⟶ afterML := L.inv
    let rawTail : omegaLTarget ⟶ afterML := x₀ ≫ x₁ ≫ lInv
    let tailInput : omegaLTarget ⟶ finalObj :=
      x₀ ≫ x₁ ≫ lInv ≫ mapLeft
    let wLeft : omegaLTarget ⟶ assocTarget := Wf ◁ Ωgh.hom
    let omegaR : transportSource ⟶ Wfg ≫ Wh := ΩR.hom
    let omegaFG : (Wfg ≫ Wh) ⟶ (Wf ≫ Wg) ≫ Wh :=
      Ωfg.hom ▷ Wh
    let assocW : ((Wf ≫ Wg) ≫ Wh) ⟶ assocTarget :=
      (α_ Wf Wg Wh).hom
    let wBlockL : transportSource ⟶ assocTarget :=
      wAlpha ≫ omegaL ≫ wLeft
    let wBlockR : transportSource ⟶ assocTarget :=
      omegaR ≫ omegaFG ≫ assocW
    have hML : ml = kT ≫ omegaL ≫ rawTail := by
      dsimp only [ml, kT, omegaL, rawTail, x₀, x₁, lInv]
      exact inversePrelaxMapCompImageIso_hom hF f (g ≫ h)
    have hRawAppend : rawTail ≫ mapLeft = tailInput := by
      calc
        _ = x₀ ≫ ((x₁ ≫ lInv) ≫ mapLeft) :=
          @Category.assoc targetHom targetCategory _ _ _ _
            x₀ (x₁ ≫ lInv) mapLeft
        _ = x₀ ≫ (x₁ ≫ (lInv ≫ mapLeft)) :=
          congrArg (fun z => x₀ ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              x₁ lInv mapLeft)
        _ = _ := rfl
    have hMLFrame :
        mapAlpha ≫ (ml ≫ mapLeft) =
          (mapAlpha ≫ kT) ≫ (omegaL ≫ tailInput) := by
      calc
        _ = mapAlpha ≫ ((kT ≫ (omegaL ≫ rawTail)) ≫ mapLeft) :=
          congrArg
            (fun z : afterAlpha ⟶ afterML =>
              mapAlpha ≫ (z ≫ mapLeft))
            hML
        _ = mapAlpha ≫
            (kT ≫ ((omegaL ≫ rawTail) ≫ mapLeft)) :=
          congrArg (fun z => mapAlpha ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              kT (omegaL ≫ rawTail) mapLeft)
        _ = mapAlpha ≫
            (kT ≫ (omegaL ≫ (rawTail ≫ mapLeft))) :=
          congrArg (fun z => mapAlpha ≫ (kT ≫ z))
            (@Category.assoc targetHom targetCategory _ _ _ _
              omegaL rawTail mapLeft)
        _ = mapAlpha ≫ (kT ≫ (omegaL ≫ tailInput)) :=
          congrArg (fun z => mapAlpha ≫ (kT ≫ (omegaL ≫ z)))
            hRawAppend
        _ = _ :=
          (@Category.assoc targetHom targetCategory _ _ _ _
            mapAlpha kT (omegaL ≫ tailInput)).symm
    have hKappaContext :
        (mapAlpha ≫ kT) ≫ (omegaL ≫ tailInput) =
          (kS ≫ wAlpha) ≫ (omegaL ≫ tailInput) :=
      congrArg
        (fun z : startObj ⟶ transportTarget =>
          z ≫ (omegaL ≫ tailInput))
        hκAssoc
    have hTailContext :
        (kS ≫ wAlpha) ≫ (omegaL ≫ tailInput) =
          kS ≫ (wAlpha ≫ (omegaL ≫ (wLeft ≫ commonTail))) := by
      have hRegroup :
          (kS ≫ wAlpha) ≫ (omegaL ≫ tailInput) =
            kS ≫ (wAlpha ≫ (omegaL ≫ tailInput)) :=
        @Category.assoc targetHom targetCategory _ _ _ _
          kS wAlpha (omegaL ≫ tailInput)
      have hTailTyped : tailInput = wLeft ≫ commonTail := hLeftTail
      have hReplace :
          kS ≫ (wAlpha ≫ (omegaL ≫ tailInput)) =
            kS ≫ (wAlpha ≫ (omegaL ≫ (wLeft ≫ commonTail))) :=
        congrArg
          (fun z : omegaLTarget ⟶ finalObj =>
            kS ≫ (wAlpha ≫ (omegaL ≫ z)))
          hTailTyped
      exact hRegroup.trans hReplace
    have hBlockCommonLeft :
        wAlpha ≫ (omegaL ≫ (wLeft ≫ commonTail)) =
          wBlockL ≫ commonTail := by
      calc
        _ = wAlpha ≫ ((omegaL ≫ wLeft) ≫ commonTail) :=
          congrArg (fun z => wAlpha ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              omegaL wLeft commonTail).symm
        _ = (wAlpha ≫ (omegaL ≫ wLeft)) ≫ commonTail :=
          (@Category.assoc targetHom targetCategory _ _ _ _
            wAlpha (omegaL ≫ wLeft) commonTail).symm
        _ = _ := rfl
    have hBlockContext :
        kS ≫ (wAlpha ≫ (omegaL ≫ (wLeft ≫ commonTail))) =
          kS ≫ (wBlockL ≫ commonTail) :=
      congrArg (fun z : transportSource ⟶ finalObj => kS ≫ z)
        hBlockCommonLeft
    have hWTyped : wBlockL = wBlockR := by
      dsimp only [wBlockL, wBlockR, wAlpha, omegaL, wLeft,
        omegaR, omegaFG, assocW]
      exact hWAssoc
    have hWContext :
        kS ≫ (wBlockL ≫ commonTail) =
          kS ≫ (wBlockR ≫ commonTail) :=
      congrArg
        (fun z : transportSource ⟶ assocTarget =>
          kS ≫ (z ≫ commonTail))
        hWTyped
    have hBlockCommonRight :
        wBlockR ≫ commonTail =
          omegaR ≫ (omegaFG ≫ (assocW ≫ commonTail)) := by
      calc
        _ = omegaR ≫ ((omegaFG ≫ assocW) ≫ commonTail) :=
          @Category.assoc targetHom targetCategory _ _ _ _
            omegaR (omegaFG ≫ assocW) commonTail
        _ = _ :=
          congrArg (fun z => omegaR ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              omegaFG assocW commonTail)
    have hFinishLeft :
        kS ≫ (wBlockR ≫ commonTail) =
          κs.hom ≫ ΩR.hom ≫ (Ωfg.hom ▷ Wh) ≫
            (α_ Wf Wg Wh).hom ≫ commonTail := by
      have hContext := congrArg
        (fun z : transportSource ⟶ finalObj => kS ≫ z)
        hBlockCommonRight
      exact hContext
    have hStartLeft :
        F.map₂ (G.map₂ (α_ f g h).hom) ≫ ML.hom ≫
            F.map₂ (G.map f ◁ Ngh.hom) =
          mapAlpha ≫ (ml ≫ mapLeft) := rfl
    exact hStartLeft.trans
      (hMLFrame.trans
        (hKappaContext.trans
          (hTailContext.trans
            (hBlockContext.trans (hWContext.trans hFinishLeft)))))
  have hRight :
      MR.hom ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
          F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
        κs.hom ≫ ΩR.hom ≫ (Ωfg.hom ▷ Wh) ≫
          (α_ Wf Wg Wh).hom ≫ commonTail := by
    let startObj : Oa ⟶ Od := F.map (G.map ((f ≫ g) ≫ h))
    let transportSource : Oa ⟶ Od :=
      (homTransport hF a d).obj ((f ≫ g) ≫ h)
    let rightTailSource : Oa ⟶ Od := Wfg ≫ Wh
    let afterMR : Oa ⟶ Od :=
      F.map (G.map (f ≫ g) ≫ G.map h)
    let afterMapped : Oa ⟶ Od :=
      F.map ((G.map f ≫ G.map g) ≫ G.map h)
    let assocTarget : Oa ⟶ Od := Wf ≫ (Wg ≫ Wh)
    let finalObj : Oa ⟶ Od :=
      F.map (G.map f ≫ (G.map g ≫ G.map h))
    let mr : startObj ⟶ afterMR := MR.hom
    let kS : startObj ⟶ transportSource := κs.hom
    let omegaR : transportSource ⟶ rightTailSource := ΩR.hom
    let x₀ : rightTailSource ⟶ F.map (G.map (f ≫ g)) ≫ Wh :=
      κfg.inv ▷ Wh
    let x₁ : (F.map (G.map (f ≫ g)) ≫ Wh) ⟶
        F.map (G.map (f ≫ g)) ≫ C₁ :=
      F.map (G.map (f ≫ g)) ◁ κh.inv
    let uInv : (F.map (G.map (f ≫ g)) ≫ C₁) ⟶ afterMR := U.inv
    let mapRight : afterMR ⟶ afterMapped :=
      F.map₂ (Nfg.hom ▷ G.map h)
    let mapAssoc : afterMapped ⟶ finalObj :=
      F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom
    let rawTail : rightTailSource ⟶ afterMR := x₀ ≫ x₁ ≫ uInv
    let tailInput : rightTailSource ⟶ finalObj :=
      x₀ ≫ x₁ ≫ uInv ≫ mapRight ≫ mapAssoc
    let omegaFG : rightTailSource ⟶ (Wf ≫ Wg) ≫ Wh :=
      Ωfg.hom ▷ Wh
    let assocW : ((Wf ≫ Wg) ≫ Wh) ⟶ assocTarget :=
      (α_ Wf Wg Wh).hom
    let rightResult : rightTailSource ⟶ finalObj :=
      omegaFG ≫ assocW ≫ commonTail
    have hMR : mr = kS ≫ omegaR ≫ rawTail := by
      dsimp only [mr, kS, omegaR, rawTail, x₀, x₁, uInv]
      exact inversePrelaxMapCompImageIso_hom hF (f ≫ g) h
    have hRawAppend :
        rawTail ≫ (mapRight ≫ mapAssoc) = tailInput := by
      calc
        _ = x₀ ≫ ((x₁ ≫ uInv) ≫ (mapRight ≫ mapAssoc)) :=
          @Category.assoc targetHom targetCategory _ _ _ _
            x₀ (x₁ ≫ uInv) (mapRight ≫ mapAssoc)
        _ = x₀ ≫
            (x₁ ≫ (uInv ≫ (mapRight ≫ mapAssoc))) :=
          congrArg (fun z => x₀ ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              x₁ uInv (mapRight ≫ mapAssoc))
        _ = _ := rfl
    have hMRFrame :
        mr ≫ (mapRight ≫ mapAssoc) =
          kS ≫ (omegaR ≫ tailInput) := by
      calc
        _ = (kS ≫ (omegaR ≫ rawTail)) ≫
            (mapRight ≫ mapAssoc) :=
          congrArg
            (fun z : startObj ⟶ afterMR =>
              z ≫ (mapRight ≫ mapAssoc))
            hMR
        _ = kS ≫
            ((omegaR ≫ rawTail) ≫ (mapRight ≫ mapAssoc)) :=
          @Category.assoc targetHom targetCategory _ _ _ _
            kS (omegaR ≫ rawTail) (mapRight ≫ mapAssoc)
        _ = kS ≫
            (omegaR ≫ (rawTail ≫ (mapRight ≫ mapAssoc))) :=
          congrArg (fun z => kS ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              omegaR rawTail (mapRight ≫ mapAssoc))
        _ = _ :=
          congrArg (fun z => kS ≫ (omegaR ≫ z)) hRawAppend
    have hTailContext :
        kS ≫ (omegaR ≫ tailInput) =
          kS ≫ (omegaR ≫ rightResult) :=
      congrArg (fun z : rightTailSource ⟶ finalObj =>
        kS ≫ (omegaR ≫ z)) hRightTail
    have hResultExpand :
        rightResult = omegaFG ≫ (assocW ≫ commonTail) := rfl
    have hResultContext :
        kS ≫ (omegaR ≫ rightResult) =
          kS ≫ (omegaR ≫ (omegaFG ≫ (assocW ≫ commonTail))) :=
      congrArg (fun z : rightTailSource ⟶ finalObj =>
        kS ≫ (omegaR ≫ z)) hResultExpand
    have hFinishRight :
        kS ≫ (omegaR ≫ (omegaFG ≫ (assocW ≫ commonTail))) =
          κs.hom ≫ ΩR.hom ≫ (Ωfg.hom ▷ Wh) ≫
            (α_ Wf Wg Wh).hom ≫ commonTail := rfl
    have hStartRight :
        MR.hom ≫ F.map₂ (Nfg.hom ▷ G.map h) ≫
            F.map₂ (α_ (G.map f) (G.map g) (G.map h)).hom =
          mr ≫ (mapRight ≫ mapAssoc) := rfl
    exact hStartRight.trans
      (hMRFrame.trans
        (hTailContext.trans (hResultContext.trans hFinishRight)))
  apply (localMapFullyFaithful hF a d).map_injective
  let σa := objPreimage hF a
  let σb := objPreimage hF b
  let σc := objPreimage hF c
  let σd := objPreimage hF d
  let Gf0 : σa ⟶ σb := G.map f
  let Gg0 : σb ⟶ σc := G.map g
  let Gh0 : σc ⟶ σd := G.map h
  let l0 :
      G.map ((f ≫ g) ≫ h) ⟶ G.map (f ≫ (g ≫ h)) :=
    G.map₂ (α_ f g h).hom
  let l1 :
      G.map (f ≫ (g ≫ h)) ⟶ Gf0 ≫ G.map (g ≫ h) :=
    (inversePrelaxMapCompIso hF f (g ≫ h)).hom
  let l2 :
      Gf0 ≫ G.map (g ≫ h) ⟶ Gf0 ≫ (Gg0 ≫ Gh0) :=
    Gf0 ◁ (inversePrelaxMapCompIso hF g h).hom
  let r0 :
      G.map ((f ≫ g) ≫ h) ⟶ G.map (f ≫ g) ≫ Gh0 :=
    (inversePrelaxMapCompIso hF (f ≫ g) h).hom
  let r1 :
      G.map (f ≫ g) ≫ Gh0 ⟶ (Gf0 ≫ Gg0) ≫ Gh0 :=
    (inversePrelaxMapCompIso hF f g).hom ▷ Gh0
  let r2 :
      (Gf0 ≫ Gg0) ≫ Gh0 ⟶ Gf0 ≫ (Gg0 ≫ Gh0) :=
    (α_ Gf0 Gg0 Gh0).hom
  let lTail :
      G.map (f ≫ (g ≫ h)) ⟶ Gf0 ≫ (Gg0 ≫ Gh0) :=
    l1 ≫ l2
  let rTail :
      G.map (f ≫ g) ≫ Gh0 ⟶ Gf0 ≫ (Gg0 ≫ Gh0) :=
    r1 ≫ r2
  change F.map₂ (l0 ≫ lTail) = F.map₂ (r0 ≫ rTail)
  have hMapLWhole :
      F.map₂ (l0 ≫ lTail) = F.map₂ l0 ≫ F.map₂ lTail :=
    F.toPrelaxFunctor.map₂_comp l0 lTail
  have hMapLTail :
      F.map₂ lTail = F.map₂ l1 ≫ F.map₂ l2 :=
    F.toPrelaxFunctor.map₂_comp l1 l2
  have hMapRWhole :
      F.map₂ (r0 ≫ rTail) = F.map₂ r0 ≫ F.map₂ rTail :=
    F.toPrelaxFunctor.map₂_comp r0 rTail
  have hMapRTail :
      F.map₂ rTail = F.map₂ r1 ≫ F.map₂ r2 :=
    F.toPrelaxFunctor.map₂_comp r1 r2
  have hMapML := inversePrelaxMapCompIso_hom_map hF f (g ≫ h)
  change F.map₂ l1 = ML.hom at hMapML
  have hMapMR := inversePrelaxMapCompIso_hom_map hF (f ≫ g) h
  change F.map₂ r0 = MR.hom at hMapMR
  have eLeftTail :
      F.map₂ lTail = ML.hom ≫ F.map₂ l2 :=
    Eq.trans hMapLTail
      (congrArg (fun z => z ≫ F.map₂ l2) hMapML)
  have eRightTail :
      F.map₂ rTail = F.map₂ r1 ≫ F.map₂ r2 :=
    hMapRTail
  have eLeft :
      F.map₂ (l0 ≫ lTail) =
        F.map₂ l0 ≫ (ML.hom ≫ F.map₂ l2) :=
    Eq.trans hMapLWhole
      (congrArg (fun z => F.map₂ l0 ≫ z) eLeftTail)
  have eReplaceMR :
      F.map₂ r0 ≫ F.map₂ rTail =
        MR.hom ≫ F.map₂ rTail :=
    congrArg (fun z => z ≫ F.map₂ rTail) hMapMR
  have eRight :
      F.map₂ (r0 ≫ rTail) =
        MR.hom ≫ (F.map₂ r1 ≫ F.map₂ r2) :=
    Eq.trans hMapRWhole
      (Eq.trans eReplaceMR
        (congrArg (fun z => MR.hom ≫ z) eRightTail))
  exact eLeft.trans ((hLeft.trans hRight.symm).trans eRight.symm)

end CategoryTheory.Pseudofunctor.IsBiequivalence
