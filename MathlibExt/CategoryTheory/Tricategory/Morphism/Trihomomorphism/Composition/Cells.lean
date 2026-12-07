/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
Contributor: Avocado
-/

module

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.Data
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Cells
import MathlibExt.CategoryTheory.Tricategory.Tactic.Coherence
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality

/-!
# Trihomomorphism composition — cells

Gurski *An algebraic theory of tricategories*, Section 4.1.

Given `F : S → T` and `G : T → U` as `TrihomCells`, the composite modifications
`γ^{G∘F}` and `δ^{G∘F}` are obtained by expanding the composite source pasting to isolate
`G` applied to the source, applying `G` to the component modification, then applying
the corresponding modification of `G`. Only bicategorical coherence is used beyond the given
modification data.

This file constructs composite `γ` and `δ`. Their naturality proofs live in
`GammaNaturality` and `DeltaNaturality`; composite `ω` and its naturality live
in `Omega` and `OmegaNaturality`. `CompCells` assembles these comparison cells
and naturality fields into `TrihomCells.comp`. The remaining full
`Trihomomorphism` coherence axioms and assembly are outside this foundation.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData TricategoryCells
open Tricategory.TrihomData
open scoped Pseudofunctor.StrongTrans

namespace Tricategory

namespace TrihomCells

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]

/-- Raw expansion of the composite `γ` source pasting `K.gammaSrc f` for `K = comp F G`
to isolate `G` applied to `F.gammaSrc f` after the unit/composition prefix
`ι^G ▷ - ≫ χ^G`. This has the raw pasting type
`((G.iotaApp ≫ G.map₂ (F.iotaApp)) ▷ₜ G.map₁ (F.map₁ f)) ≫ ((B ≫ C) ≫ D) ≅ (A ≫ B0) ≫ ...`
and is cast in `compGammaExpand` to the typed endpoints
`K.gammaSrc f ≅ (prefix ≫ G.map₂ (F.gammaSrc f))`. This iso is the exact `have expand`
used in `compGamma`, factored out as a shared definition for `GammaNaturality`. -/
public def compGammaExpandRaw (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) :
    let A := G.toTrihomData.iotaApp (F.toTrihomData.obj a) ▷ₜ
      G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let B := G.toTrihomData.chiApp (F.toTrihomData.map₁ (𝟙 a)) (F.toTrihomData.map₁ f)
    let B0 := G.toTrihomData.chiApp (𝟙 (F.toTrihomData.obj a)) (F.toTrihomData.map₁ f)
    let C := G.toTrihomData.map₂ (F.toTrihomData.chiApp (𝟙 a) f)
    let D := G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f))
    let Y :=
      ((G.toTrihomData.iotaApp (F.toTrihomData.obj a) ≫
          G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)) ▷ₜ
        G.toTrihomData.map₁ (F.toTrihomData.map₁ f)) ≫
        ((B ≫ C) ≫ D)
    let Z := (A ≫ B0) ≫
      G.toTrihomData.map₂
        ((F.toTrihomData.iotaApp a ▷ₜ F.toTrihomData.map₁ f) ≫
          (F.toTrihomData.chiApp (𝟙 a) f ≫ F.toTrihomData.map₂ (lUnit₂ f)))
    Y ≅ Z := by
  let A :=
    G.toTrihomData.iotaApp (F.toTrihomData.obj a) ▷ₜ
      G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let A1 :=
    G.toTrihomData.map₂ (F.toTrihomData.iotaApp a) ▷ₜ
      G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let B := G.toTrihomData.chiApp (F.toTrihomData.map₁ (𝟙 a)) (F.toTrihomData.map₁ f)
  let B0 := G.toTrihomData.chiApp (𝟙 (F.toTrihomData.obj a)) (F.toTrihomData.map₁ f)
  let C := G.toTrihomData.map₂ (F.toTrihomData.chiApp (𝟙 a) f)
  let D := G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f))
  let P := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a ▷ₜ F.toTrihomData.map₁ f)
  let Tail := (B ≫ C) ≫ D
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let I := whiskerRightIso (whiskerRightComp p q h) Tail ≪≫ α_ A A1 Tail
  let J := whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
  let Jouter := whiskerLeftIso A J
  let L :=
    Bicategory.twoFactorComparisonIso (Iso.refl A)
      (Bicategory.twoFactorComparisonIso
        (G.toTrihomData.chiNatWhiskerRight (F.toTrihomData.iotaApp a) (F.toTrihomData.map₁ f))
        (Iso.refl (C ≫ D)))
  let M := whiskerLeftIso A (α_ B0 P (C ≫ D)) ≪≫ (α_ A B0 (P ≫ (C ≫ D))).symm
  let N :=
    Bicategory.twoFactorComparisonIso (Iso.refl (A ≫ B0))
      (G.toTrihomData.mapComp₃ (F.toTrihomData.iotaApp a ▷ₜ F.toTrihomData.map₁ f)
        (F.toTrihomData.chiApp (𝟙 a) f) (F.toTrihomData.map₂ (lUnit₂ f))).symm
  exact (((I ≪≫ Jouter) ≪≫ L) ≪≫ M) ≪≫ N

/-- Expands the composite `γ` source pasting `K.gammaSrc f` for `K = comp F G`
to isolate `G` applied to `F.gammaSrc f` after the unit/composition prefix
`ι^G ▷ - ≫ χ^G`. This Iso is the exact `have expand` used in `compGamma`,
factored out as a shared definition for `GammaNaturality`. -/
public def compGammaExpand (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).gammaSrc f ≅
      ((G.iotaApp (F.obj a) ▷ₜ G.map₁ (F.map₁ f)) ≫ G.chiApp (𝟙 (F.obj a)) (F.map₁ f)) ≫
        G.map₂ (F.gammaSrc f) := by
  let n := compGammaExpandRaw F G f
  let A :=
    G.toTrihomData.iotaApp (F.toTrihomData.obj a) ▷ₜ
      G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let B := G.toTrihomData.chiApp (F.toTrihomData.map₁ (𝟙 a)) (F.toTrihomData.map₁ f)
  let B0 := G.toTrihomData.chiApp (𝟙 (F.toTrihomData.obj a)) (F.toTrihomData.map₁ f)
  let C := G.toTrihomData.map₂ (F.toTrihomData.chiApp (𝟙 a) f)
  let D := G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f))
  let Y :=
    ((G.toTrihomData.iotaApp (F.toTrihomData.obj a) ≫
        G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)) ▷ₜ
      G.toTrihomData.map₁ (F.toTrihomData.map₁ f)) ≫
      ((B ≫ C) ≫ D)
  let Z := (A ≫ B0) ≫
    G.toTrihomData.map₂
      ((F.toTrihomData.iotaApp a ▷ₜ F.toTrihomData.map₁ f) ≫
        (F.toTrihomData.chiApp (𝟙 a) f ≫ F.toTrihomData.map₂ (lUnit₂ f)))
  let Y' := (TrihomData.comp F.toTrihomData G.toTrihomData).gammaSrc f
  let Z' :=
    ((G.toTrihomData.iotaApp (F.toTrihomData.obj a) ▷ₜ
        G.toTrihomData.map₁ (F.toTrihomData.map₁ f)) ≫
      G.toTrihomData.chiApp (𝟙 (F.toTrihomData.obj a)) (F.toTrihomData.map₁ f)) ≫
    G.toTrihomData.map₂ (F.toTrihomData.gammaSrc f)
  have hY : Y = Y' := by
    dsimp only [Y, Y']
    simp only [TrihomData.gammaSrc, TrihomData.comp_iotaApp, TrihomData.comp_chiApp,
      TrihomData.comp_map₁, TrihomData.comp_map₂, TrihomData.comp_obj]
    dsimp only [B, C, D]
    rfl
  have hZ : Z = Z' := by
    dsimp only [Z, Z']
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
    rfl
  exact cast hType n

/-- Composite `γ` for `G ∘ F`, oriented `K.gammaSrc f ⟶ K.gammaTgt f`. -/
def compGamma (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).gammaSrc f ≅
    (TrihomData.comp F.toTrihomData G.toTrihomData).gammaTgt f := by
  let Kfull := TrihomData.comp F.toTrihomData G.toTrihomData
  let pfx : 𝟙 (G.obj (F.obj a)) ≫ G.toTrihomData.map₁ (F.toTrihomData.map₁ f) ⟶
      G.toTrihomData.map₁ (𝟙 (F.toTrihomData.obj a) ≫ F.toTrihomData.map₁ f) :=
    (G.toTrihomData.iotaApp (F.toTrihomData.obj a) ▷ₜ G.toTrihomData.map₁ (F.toTrihomData.map₁ f)) ≫
      G.toTrihomData.chiApp (𝟙 (F.toTrihomData.obj a)) (F.toTrihomData.map₁ f)
  let beforeF : 𝟙 (G.obj (F.obj a)) ≫ G.toTrihomData.map₁ (F.toTrihomData.map₁ f) ⟶
      G.toTrihomData.map₁ (F.toTrihomData.map₁ f) :=
    pfx ≫ G.toTrihomData.map₂ (F.toTrihomData.gammaSrc f)
  let afterF : 𝟙 (G.obj (F.obj a)) ≫ G.toTrihomData.map₁ (F.toTrihomData.map₁ f) ⟶
      G.toTrihomData.map₁ (F.toTrihomData.map₁ f) :=
    pfx ≫ G.toTrihomData.map₂ (F.toTrihomData.gammaTgt f)
  have expand : Kfull.gammaSrc f ≅ beforeF := compGammaExpand F G f
  refine Iso.trans (Iso.trans expand (whiskerLeftIso pfx (G.toTrihomData.map₃Iso (F.gamma f)))) ?_
  · dsimp only [afterF, pfx, TrihomData.gammaTgt, TrihomData.gammaSrc, Kfull,
      TrihomData.comp, TrihomData.compGraphHom, GraphHom.comp, Function.comp_apply,
      TrihomData.comp_map₁, TrihomData.comp_obj]
    refine (Iso.trans (α_ _ _ _) (G.gamma (F.toTrihomData.map₁ f)) : afterF ≅ Kfull.gammaTgt f)

/-- Composite `δ` for `G ∘ F`, oriented `K.deltaSrc f ⟶ K.deltaTgt f`. -/
def compDelta (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrc f ≅
    (TrihomData.comp F.toTrihomData G.toTrihomData).deltaTgt f := by
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let x := F.map₁ f
  let tail : G.map₁ (x ≫ 𝟙 (F.obj b)) ⟶ G.map₁ (F.map₁ (f ≫ 𝟙 b)) :=
    G.map₂ (x ◁ₜ F.iotaApp b) ≫ G.map₂ (F.chiApp f (𝟙 b))
  let beforeG : G.map₁ x ⟶ G.map₁ (F.map₁ (f ≫ 𝟙 b)) :=
    G.map₂ (rUnit₂Inv x) ≫ tail
  let afterG : G.map₁ x ⟶ G.map₁ (F.map₁ (f ≫ 𝟙 b)) :=
    G.deltaTgt x ≫ tail
  let afterF : G.map₁ (F.map₁ f) ⟶ G.map₁ (F.map₁ (f ≫ 𝟙 b)) :=
    G.map₂ (F.deltaTgt f)
  have expandSrc : K.deltaSrc f ≅ G.map₂ (F.deltaSrc f) := by
    simp only [TrihomData.deltaSrc, TrihomData.comp_map₂, K]
    exact Iso.refl _
  let mapF : G.map₂ (F.deltaSrc f) ≅ afterF :=
    G.map₃Iso (F.delta f)
  have splitF : afterF ≅ beforeG := by
    dsimp [afterF, beforeG, tail, TrihomData.deltaTgt, TrihomData.deltaSrc]
    exact G.mapComp₃ (rUnit₂Inv x) (x ◁ₜ F.iotaApp b) (F.chiApp f (𝟙 b))
  let mapG : beforeG ≅ afterG :=
    whiskerRightIso (G.delta x) tail
  have collapse : afterG ≅ K.deltaTgt f := by
    dsimp only [afterG, tail, K, TrihomData.deltaTgt]
    rw! (castMode := .all) [TrihomData.comp_map₁]
    rw! (castMode := .all) [TrihomData.comp_iotaApp]
    rw! (castMode := .all) [TrihomData.comp_chiApp]
    let A := rUnit₂Inv (G.map₁ x)
    let B := G.map₁ x ◁ₜ G.iotaApp (F.obj b)
    let C := G.chiApp x (𝟙 (F.obj b))
    let D := G.map₂ (x ◁ₜ F.iotaApp b)
    let E := G.map₂ (F.chiApp f (𝟙 b))
    let Bx := G.map₁ x ◁ₜ G.map₂ (F.iotaApp b)
    let Cx := G.chiApp x (F.map₁ (𝟙 b))
    let BK := G.map₁ x ◁ₜ (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))
    exact calc
      _ ≅ A ≫ B ≫ C ≫ D ≫ E := bicategoricalIso _ _
      _ ≅ A ≫ B ≫ ((C ≫ D) ≫ E) := whiskerLeftIso A (whiskerLeftIso B (α_ C D E).symm)
      _ ≅ A ≫ B ≫ ((Bx ≫ Cx) ≫ E) :=
        whiskerLeftIso A
          (whiskerLeftIso B
            (whiskerRightIso (G.chiNatWhiskerLeft x (F.iotaApp b)).symm E))
      _ ≅ A ≫ B ≫ (Bx ≫ (Cx ≫ E)) := whiskerLeftIso A (whiskerLeftIso B (α_ Bx Cx E))
      _ ≅ A ≫ ((B ≫ Bx) ≫ (Cx ≫ E)) := whiskerLeftIso A (α_ B Bx (Cx ≫ E)).symm
      _ ≅ A ≫ (BK ≫ (Cx ≫ E)) :=
        whiskerLeftIso A
          (whiskerRightIso
            (whiskerLeftComp (G.map₁ x) (G.iotaApp (F.obj b))
              (G.map₂ (F.iotaApp b))).symm
            (Cx ≫ E))
      _ ≅ A ≫ BK ≫ Cx ≫ E := bicategoricalIso _ _
      _ ≅ _ := by dsimp only [A, BK, Cx, E, x]; exact Iso.refl _
  exact Iso.trans (Iso.trans (Iso.trans (Iso.trans expandSrc mapF) splitF) mapG) collapse

end TrihomCells

namespace TrihomData

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]

/-- Composite `mapSquare` factors through `G.mapSquare` after `F.mapSquare`.

This is the naturality-square analogue of pseudofunctor composition preserving
`map₂Iso`. It is used to align `γ` and `δ` naturality across the composite
without unfolding `compGamma` or `compDelta` bodies. -/
lemma comp_mapSquare (F : TrihomData S T) (G : TrihomData T U) {a b : S}
    {x y z w : a ⟶ b} {p : x ⟶ y} {q : y ⟶ w} {p' : x ⟶ z} {q' : z ⟶ w}
    (s : p ≫ q ≅ p' ≫ q') :
    (TrihomData.comp F G).mapSquare s = G.mapSquare (F.mapSquare s) := by
  change ((((F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))).mapComp p q).symm ≪≫
      ((F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))).map₂Iso s ≪≫
      ((F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))).mapComp p' q') = _
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Pseudofunctor.comp_mapComp_inv_component,
    Pseudofunctor.comp_mapComp_hom_component, Pseudofunctor.comp_map₂',
    Pseudofunctor.map₂Iso_hom', TrihomData.mapSquare, PrelaxFunctor.map₂_comp, Category.assoc]
  dsimp only [TrihomData.map₂]
  set_option backward.isDefEq.respectTransparency false in
    simp only [Category.assoc]

/-- Composite `mapComp₃` factors through `G.map₃Iso` of `F.mapComp₃` and `G.mapComp₃`.

This is the threefold-composite analogue of `comp_mapSquare`: it isolates how
the composite's composition constraint splits across `F` and `G`, and is used
to align `mapComp₃` occurrences across the composite without unfolding
`TrihomData.comp`. -/
theorem comp_mapComp₃_factor (F : TrihomData S T) (G : TrihomData T U)
    {a b : S} {x y z w : a ⟶ b} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ w) :
    (TrihomData.comp F G).mapComp₃ p q r =
      G.map₃Iso (F.mapComp₃ p q r) ≪≫ G.mapComp₃ (F.map₂ p) (F.map₂ q) (F.map₂ r) := by
  have hL : (TrihomData.comp F G).mapComp₃ p q r =
      ((((F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))).mapComp p (q ≫ r) ≪≫
        whiskerLeftIso (G.map₂ (F.map₂ p))
          (((F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))).mapComp q r))) := rfl
  have hR : G.map₃Iso (F.mapComp₃ p q r) ≪≫ G.mapComp₃ (F.map₂ p) (F.map₂ q) (F.map₂ r) =
      ((G.homPf (F.obj a) (F.obj b)).map₂Iso
          ((F.homPf a b).mapComp p (q ≫ r) ≪≫
            whiskerLeftIso (F.map₂ p) ((F.homPf a b).mapComp q r)) ≪≫
        ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) (F.map₂ q ≫ F.map₂ r) ≪≫
          whiskerLeftIso (G.map₂ (F.map₂ p))
            ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q) (F.map₂ r)))) := rfl
  have k1 := Pseudofunctor.comp_mapComp_hom_component (F.homPf a b)
    (G.homPf (F.obj a) (F.obj b)) p (q ≫ r)
  have k2 := Pseudofunctor.comp_mapComp_hom_component (F.homPf a b)
    (G.homPf (F.obj a) (F.obj b)) q r
  have wG := whiskerLeftIso_hom (G.map₂ (F.map₂ p))
    (((F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))).mapComp q r)
  have wF := whiskerLeftIso_hom (F.map₂ p) ((F.homPf a b).mapComp q r)
  have mI := Pseudofunctor.map₂Iso_hom'
    (G.homPf (F.obj a) (F.obj b))
    ((F.homPf a b).mapComp p (q ≫ r) ≪≫
      whiskerLeftIso (F.map₂ p) ((F.homPf a b).mapComp q r))
  rw [hL, hR]
  apply Iso.ext
  change ((((F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))).mapComp p (q ≫ r)).hom ≫
      (whiskerLeftIso (G.map₂ (F.map₂ p))
        (((F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))).mapComp q r)).hom) = _
  simp only [Iso.trans_hom]
  rw [k1, wG, k2, mI]
  simp only [Iso.trans_hom]
  rw [wF]
  simp only [PrelaxFunctor.map₂_comp, Category.assoc]
  simp only [Pseudofunctor.map₂_whisker_left]
  simp only [whiskerLeftIso_hom, Category.assoc]
  have d : (G.map₂ (F.map₂ p) ◁
        ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom) ≫
          ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
            ((F.homPf a b).map r)).hom)) =
      ((G.map₂ (F.map₂ p) ◁
        (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)) ≫
        (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
            ((F.homPf a b).map r)).hom)) :=
    Bicategory.whiskerLeft_comp _ _ _
  have g1 : ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map p)
        ((F.homPf a b).map (q ≫ r))).hom =
      ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
        ((F.homPf a b).map (q ≫ r))).hom := rfl
  have b1 : (G.map₂ (F.map₂ p) ◁
        (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)) =
      ((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
        (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)) := rfl
  have cc : (G.map₂ (F.map₂ p) ◁
        ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
          ((F.homPf a b).map r)).hom) =
      (G.map₂ (F.map₂ p) ◁
        ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q) (F.map₂ r)).hom) := rfl
  have gi : (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
        ((F.homPf a b).map q ≫ (F.homPf a b).map r)).inv ≫
      ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
        (F.map₂ q ≫ F.map₂ r)).hom) = 𝟙 _ :=
    Iso.inv_hom_id _
  have eC : (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q) (F.map₂ r)).hom) =
        (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map q ≫ (F.homPf a b).map r)).inv ≫
          (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            (F.map₂ q ≫ F.map₂ r)).hom ≫
            (G.map₂ (F.map₂ p) ◁
              ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q)
                (F.map₂ r)).hom))) :=
    ((Category.id_comp _).symm.trans
      (congrArg (· ≫ (G.map₂ (F.map₂ p) ◁
        ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q) (F.map₂ r)).hom))
        gi.symm)).trans
      (Category.assoc _ _ _)
  have a2b : (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
          ((F.homPf a b).map (q ≫ r))).hom ≫
        ((G.map₂ (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom)) ≫
          (G.map₂ (F.map₂ p) ◁
            ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
              ((F.homPf a b).map r)).hom))) =
      ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
          (G.map₂ (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom))) ≫
        (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
            ((F.homPf a b).map r)).hom)) :=
    (Category.assoc _ _ _).symm
  have s3a : ((((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
          (G.map₂ (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom))) ≫
        (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
            ((F.homPf a b).map r)).hom)) =
      ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
          (G.map₂ (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom))) ≫
        (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
            ((F.homPf a b).map r)).hom)) :=
    congrArg (fun s => (s ≫ (G.map₂ (F.map₂ p) ◁
        (G.homPf (F.obj a) (F.obj b)).map₂
          (((F.homPf a b).mapComp q r).hom))) ≫
      (G.map₂ (F.map₂ p) ◁
        ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
          ((F.homPf a b).map r)).hom)) g1
  have s3b :
    ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom) ≫
    ((G.map₂ (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)))) ≫
    ((G.map₂ (F.map₂ p) ◁
    ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q) ((F.homPf a b).map r)).hom))
      = ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
          ((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom))) ≫
        (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
            ((F.homPf a b).map r)).hom)):=
    congrArg (fun s => (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
        ((F.homPf a b).map (q ≫ r))).hom ≫ s) ≫
      (G.map₂ (F.map₂ p) ◁
        ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
          ((F.homPf a b).map r)).hom)) b1
  have s3c : ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
          ((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom))) ≫
        (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
            ((F.homPf a b).map r)).hom)) =
      ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
          ((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom))) ≫
        (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q)
            (F.map₂ r)).hom)) :=
    congrArg (fun v => (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
        ((F.homPf a b).map (q ≫ r))).hom ≫
      ((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
        (G.homPf (F.obj a) (F.obj b)).map₂
          (((F.homPf a b).mapComp q r).hom))) ≫ v) cc
  have s3d : ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
          ((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom))) ≫
        (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q)
            (F.map₂ r)).hom)) =
      ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
          ((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom))) ≫
        (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map q ≫ (F.homPf a b).map r)).inv ≫
          (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
              (F.map₂ q ≫ F.map₂ r)).hom ≫
            (G.map₂ (F.map₂ p) ◁
              ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q)
                (F.map₂ r)).hom)))) :=
    congrArg (fun u => (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
        ((F.homPf a b).map (q ≫ r))).hom ≫
      ((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
        (G.homPf (F.obj a) (F.obj b)).map₂
          (((F.homPf a b).mapComp q r).hom))) ≫ u) eC
  have a3 : ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
          ((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom))) ≫
        (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map q ≫ (F.homPf a b).map r)).inv ≫
          (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
              (F.map₂ q ≫ F.map₂ r)).hom ≫
            (G.map₂ (F.map₂ p) ◁
              ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q)
                (F.map₂ r)).hom)))) =
      (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom ≫
        (((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
            (G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom)) ≫
          (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
              ((F.homPf a b).map q ≫ (F.homPf a b).map r)).inv ≫
            (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
                (F.map₂ q ≫ F.map₂ r)).hom ≫
              (G.map₂ (F.map₂ p) ◁
                ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q)
                  (F.map₂ r)).hom))))) :=
    Category.assoc _ _ _
  have m2a :
    (((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
    ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom) ≫
    ((G.map₂ (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)) ≫
    (G.map₂ (F.map₂ p) ◁
    ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q) ((F.homPf a b).map r)).hom)))
      =
        ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
        ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom ≫
        ((G.map₂ (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂
        (((F.homPf a b).mapComp q r).hom)) ≫
        (G.map₂ (F.map₂ p) ◁
        ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
        ((F.homPf a b).map r)).hom))))) := by
    exact
      (Category.assoc ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom))
      (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom)
      (((G.map₂ (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)) ≫
      (G.map₂ (F.map₂ p) ◁
      ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q) ((F.homPf a b).map r)).hom))))
  have m2b :
    ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
    ((((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom ≫
    ((G.map₂ (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)) ≫
    (G.map₂ (F.map₂ p) ◁
    ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q) ((F.homPf a b).map r)).hom)))))
      =
        ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
        (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom ≫
        ((G.map₂ (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂
        (((F.homPf a b).mapComp q r).hom)) ≫
        (G.map₂ (F.map₂ p) ◁
        ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
        ((F.homPf a b).map r)).hom)))) := by
    exact
      (congrArg
      (fun t => ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom)) ≫ t)
      a2b).trans
      (congrArg
      (fun t => ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom)) ≫ t)
      (Category.assoc
      (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom)
      ((G.map₂ (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)))
      ((G.map₂ (F.map₂ p) ◁
      ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q) ((F.homPf a b).map r)).hom))))
  have m3 :
    ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
    (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom ≫
    ((G.map₂ (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)) ≫
    (G.map₂ (F.map₂ p) ◁
    ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q) ((F.homPf a b).map r)).hom))))
      = (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
        (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom ≫
        (((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂
        (((F.homPf a b).mapComp q r).hom)) ≫
        (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
        ((F.homPf a b).map q ≫ (F.homPf a b).map r)).inv ≫
        (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) (F.map₂ q ≫ F.map₂ r)).hom ≫
        (G.map₂ (F.map₂ p) ◁
        ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q) (F.map₂ r)).hom))))) := by
    exact
      (congrArg
      (fun t => ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom)) ≫ t)
      (Category.assoc
      (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p) ((F.homPf a b).map (q ≫ r))).hom)
      ((G.map₂ (F.map₂ p) ◁ (G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp q r).hom)))
      ((G.map₂ (F.map₂ p) ◁
      ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
      ((F.homPf a b).map r)).hom))).symm).trans
      (congrArg
      (fun t => ((G.homPf (F.obj a) (F.obj b)).map₂ (((F.homPf a b).mapComp p (q ≫ r)).hom)) ≫ t)
      (s3b.trans (s3c.trans (s3d.trans a3))))
  exact calc
      (((G.homPf (F.obj a) (F.obj b)).map₂
            (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
          ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map p)
            ((F.homPf a b).map (q ≫ r))).hom) ≫
        (G.map₂ (F.map₂ p) ◁
          ((G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp q r).hom) ≫
            ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
              ((F.homPf a b).map r)).hom)))
      = (((G.homPf (F.obj a) (F.obj b)).map₂
              (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
            ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
              ((F.homPf a b).map (q ≫ r))).hom) ≫
          ((G.map₂ (F.map₂ p) ◁
              (G.homPf (F.obj a) (F.obj b)).map₂
                (((F.homPf a b).mapComp q r).hom)) ≫
            (G.map₂ (F.map₂ p) ◁
              ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
                ((F.homPf a b).map r)).hom))) := by
        exact congrArg (fun w => ((G.homPf (F.obj a) (F.obj b)).map₂
            (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
          ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
            ((F.homPf a b).map (q ≫ r))).hom) ≫ w) d
    _ = ((G.homPf (F.obj a) (F.obj b)).map₂
            (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
          (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
              ((F.homPf a b).map (q ≫ r))).hom ≫
            ((G.map₂ (F.map₂ p) ◁
                (G.homPf (F.obj a) (F.obj b)).map₂
                  (((F.homPf a b).mapComp q r).hom)) ≫
              (G.map₂ (F.map₂ p) ◁
                ((G.homPf (F.obj a) (F.obj b)).mapComp ((F.homPf a b).map q)
                  ((F.homPf a b).map r)).hom)))) := by
        exact (m2a.trans m2b)
    _ = (G.homPf (F.obj a) (F.obj b)).map₂
            (((F.homPf a b).mapComp p (q ≫ r)).hom) ≫
          (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
              ((F.homPf a b).map (q ≫ r))).hom ≫
            (((G.homPf (F.obj a) (F.obj b)).map (F.map₂ p) ◁
                (G.homPf (F.obj a) (F.obj b)).map₂
                  (((F.homPf a b).mapComp q r).hom)) ≫
              (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
                  ((F.homPf a b).map q ≫ (F.homPf a b).map r)).inv ≫
                (((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ p)
                    (F.map₂ q ≫ F.map₂ r)).hom ≫
                  (G.map₂ (F.map₂ p) ◁
                    ((G.homPf (F.obj a) (F.obj b)).mapComp (F.map₂ q)
                      (F.map₂ r)).hom))))) := by
        exact m3

/-- Composite `mapId₂` factors through `G.map₃Iso` of `F.mapId₂` and `G.mapId₂`.

This is the unit analogue of `comp_mapComp₃_factor`: it isolates how the
composite's unit constraint splits across `F` and `G`, and is used to align the
`K.mapId₂` stage of the composite second axiom (`axiom2Right`) without unfolding
`TrihomData.comp`. The right-hand side is the Mathlib `Pseudofunctor.comp` unit
law; endpoints agree definitionally, so this is a plain `Eq` of `Iso`s, not `HEq`. -/
theorem comp_mapId₂_factor (F : TrihomData S T) (G : TrihomData T U)
    {a b : S} (f : a ⟶ b) :
    (TrihomData.comp F G).mapId₂ f =
      G.map₃Iso (F.mapId₂ f) ≪≫ G.mapId₂ (F.map₁ f) := by
  rfl

/-- Composite `χ` naturality pasting factors through `G.chiNat` and `G.mapSquare` of `F.chiNat`.

This isolates the two-factor pasting used in `comp_chiNat` without yet proving equality
to `K.chiNat`. The statement pins actual `K` endpoints definitionally via `convert`. -/
def compChiNatPasting (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    ((TrihomData.comp F G).map₂ η ⊗ₜ (TrihomData.comp F G).map₂ θ) ≫
      (TrihomData.comp F G).chiApp f' g' ≅
    (TrihomData.comp F G).chiApp f g ≫ (TrihomData.comp F G).map₂ (η ⊗ₜ θ) := by
  let e := Bicategory.twoFactorNaturalityIso (G.chiNat (F.map₂ η) (F.map₂ θ))
    (G.mapSquare (F.chiNat η θ))
  convert e using 1
  <;> simp only [comp_obj, comp_map₁, comp_map₂, comp_chiApp]
  <;> rfl

set_option maxHeartbeats 1000000 in
/-- Composite `χ` naturality equals the two-factor pasting.

This pins `(comp F G).chiNat` to `compChiNatPasting`, isolating the
factorization through `G.chiNat` and `G.mapSquare (F.chiNat)` without unfolding
`compGamma` or `compDelta`. -/
lemma comp_chiNat (F : TrihomData S T) (G : TrihomData T U) {a b c : S}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    (TrihomData.comp F G).chiNat η θ = compChiNatPasting F G η θ := by
  let s : (f, g) ⟶ (f', g') := (η, θ)
  change (compChi F G a b c).hom.naturality s = _
  let P := Pseudofunctor.prodMap (F.homPf a b) (F.homPf b c)
  let Q := Pseudofunctor.prodMap (G.homPf (F.obj a) (F.obj b))
    (G.homPf (F.obj b) (F.obj c))
  let mU := TricategoryStruct.comp' (a := G.obj (F.obj a))
    (b := G.obj (F.obj b)) (c := G.obj (F.obj c))
  let mT := TricategoryStruct.comp' (a := F.obj a) (b := F.obj b) (c := F.obj c)
  let mS := TricategoryStruct.comp' (a := a) (b := b) (c := c)
  let Fac := F.homPf a c
  let Gac := G.homPf (F.obj a) (F.obj c)
  let eLeft : Bicategory.Equivalence (P.comp (Q.comp mU)) (P.comp (mT.comp Gac)) :=
    Pseudofunctor.equivPfWhiskerLeft P (G.chi (F.obj a) (F.obj b) (F.obj c))
  let eRight0 : Bicategory.Equivalence ((P.comp mT).comp Gac) ((mS.comp Fac).comp Gac) :=
    Pseudofunctor.equivPfWhiskerRight Gac (F.chi a b c)
  let eRight : Bicategory.Equivalence (P.comp (mT.comp Gac)) (mS.comp (Fac.comp Gac)) :=
    Bicategory.Equivalence.rebase (Pseudofunctor.comp_assoc P mT Gac).symm
      (Pseudofunctor.comp_assoc mS Fac Gac).symm eRight0
  let inner := eLeft.trans eRight
  change (Bicategory.Equivalence.rebase (compChiSrc_eq F G a b c)
    (compChiTgt_eq F G a b c) inner).hom.naturality s = _
  have hOuter := Pseudofunctor.rebase_hom_naturality (compChiSrc_eq F G a b c)
    (compChiTgt_eq F G a b c) inner s
  rw! [hOuter]
  have h_inner : inner.hom.naturality s =
      Bicategory.twoFactorNaturalityIso (eLeft.hom.naturality s) (eRight.hom.naturality s) := rfl
  rw! [h_inner]
  have hRight := Pseudofunctor.rebase_hom_naturality
    (Pseudofunctor.comp_assoc P mT Gac).symm (Pseudofunctor.comp_assoc mS Fac Gac).symm
    eRight0 s
  rw! [hRight]
  have hLeft : eLeft.hom.naturality s = G.chiNat (F.map₂ η) (F.map₂ θ) := rfl
  rw! [hLeft]
  have hRight0 : eRight0.hom.naturality s = G.mapSquare (F.chiNat η θ) := rfl
  rw! [hRight0]
  unfold compChiNatPasting
  apply eq_of_heq
  refine HEq.trans (cast_heq _ _) (HEq.trans ?_ (cast_heq _ _).symm)
  congr 1
  · exact Pseudofunctor.rebase_hom_app
      (Pseudofunctor.comp_assoc P mT Gac).symm
      (Pseudofunctor.comp_assoc mS Fac Gac).symm eRight0 (f', g')
      (G.map₂ (F.chiApp f' g')) (by rfl)
  · exact Pseudofunctor.rebase_hom_app
      (Pseudofunctor.comp_assoc P mT Gac).symm
      (Pseudofunctor.comp_assoc mS Fac Gac).symm eRight0 (f, g)
      (G.map₂ (F.chiApp f g)) (by rfl)
  · apply cast_heq

universe uC vC

private theorem isoTrans_cast_target {C : Type uC} [Category.{vC} C]
    {X Y Z Z' : C} (h : Z = Z') (a : X ≅ Y) (b : Y ≅ Z) :
    HEq (a ≪≫ cast (congrArg (fun W => Y ≅ W) h) b) (a ≪≫ b) := by
  cases h
  rfl

private def leftTensorMapIdIso (F : TrihomData S T) {a b c : S}
    (h : a ⟶ b) {g g' : b ⟶ c} (u : g ⟶ g') :
    (F.map₁ h ◁ₜ F.map₂ u) ≅
      (F.map₂ (𝟙 h) ⊗ₜ F.map₂ u) :=
  comp'.map₂Iso ((F.mapId₂ h).symm.prod (Iso.refl (F.map₂ u)))

private def compLeftTensorMapIdIso (F : TrihomData S T) (G : TrihomData T U)
    {a b c : S} (h : a ⟶ b) {g g' : b ⟶ c} (u : g ⟶ g') :
    (G.map₁ (F.map₁ h) ◁ₜ G.map₂ (F.map₂ u)) ≅
      (G.map₂ (F.map₂ (𝟙 h)) ⊗ₜ G.map₂ (F.map₂ u)) :=
  comp'.map₂Iso
    ((((G.homPf (F.obj a) (F.obj b)).map₂Iso (F.mapId₂ h) ≪≫
      G.mapId₂ (F.map₁ h)).symm.prod
        (Iso.refl (G.map₂ (F.map₂ u)))))

set_option pp.universes false in
set_option pp.explicit false in
set_option pp.all false in
private lemma faceA (F : TrihomData S T) (G : TrihomData T U)
    {a b c : S} (h : a ⟶ b) {g g' : b ⟶ c} (u : g ⟶ g') :
    let k := compLeftTensorMapIdIso F G h u
    let j := (G.homPf (F.obj a) (F.obj c)).map₂Iso
      (leftTensorMapIdIso F h u)
    (k.hom ▷ G.chiApp (F.map₁ h) (F.map₁ g')) ≫
        (G.chiNat (F.map₂ (𝟙 h)) (F.map₂ u)).hom =
      (G.chiNatWhiskerLeft (F.map₁ h) (F.map₂ u)).hom ≫
        (G.chiApp (F.map₁ h) (F.map₁ g) ◁ j.hom) := by
  dsimp only
  let β : (𝟙 (F.map₁ h), F.map₂ u) ⟶
      (F.map₂ (𝟙 h), F.map₂ u) :=
    ((F.mapId₂ h).inv, 𝟙 (F.map₂ u))
  let p := leftTensorMapIdIso G (F.map₁ h) (F.map₂ u)
  let q := (chiSrc G.obj G.homPf (F.obj a) (F.obj b) (F.obj c)).map₂
    (a := (F.map₁ h, F.map₁ g))
    (b := (F.map₁ h, F.map₁ g'))
    (f := (𝟙 (F.map₁ h), F.map₂ u))
    (g := (F.map₂ (𝟙 h), F.map₂ u)) β
  let r := (G.chiNat (𝟙 (F.map₁ h)) (F.map₂ u)).hom ≫
    (G.chiApp (F.map₁ h) (F.map₁ g) ◁
      (chiTgt G.obj G.homPf (F.obj a) (F.obj b) (F.obj c)).map₂ β)
  have key := (G.chi (F.obj a) (F.obj b) (F.obj c)).hom.naturality_naturality
    (a := (F.map₁ h, F.map₁ g))
    (b := (F.map₁ h, F.map₁ g'))
    (f := (𝟙 (F.map₁ h), F.map₂ u))
    (g := (F.map₂ (𝟙 h), F.map₂ u)) β
  change q ▷ G.chiApp (F.map₁ h) (F.map₁ g') ≫
      (G.chiNat (F.map₂ (𝟙 h)) (F.map₂ u)).hom = r at key
  have htgt :
      (chiTgt G.obj G.homPf (F.obj a) (F.obj b) (F.obj c)).map₂ β =
        ((G.homPf (F.obj a) (F.obj c)).map₂Iso
          (leftTensorMapIdIso F h u)).hom := by
    rfl
  let mU := TricategoryStruct.comp' (a := G.obj (F.obj a))
    (b := G.obj (F.obj b)) (c := G.obj (F.obj c))
  let ηG :
      (𝟙 (G.map₁ (F.map₁ h)), G.map₂ (F.map₂ u)) ⟶
        (G.map₂ (𝟙 (F.map₁ h)), G.map₂ (F.map₂ u)) :=
    ((G.mapId₂ (F.map₁ h)).inv, 𝟙 (G.map₂ (F.map₂ u)))
  let θG :
      (G.map₂ (𝟙 (F.map₁ h)), G.map₂ (F.map₂ u)) ⟶
        (G.map₂ (F.map₂ (𝟙 h)), G.map₂ (F.map₂ u)) :=
    ((G.homPf (F.obj a) (F.obj b)).map₂ (F.mapId₂ h).inv,
      𝟙 (G.map₂ (F.map₂ u)))
  let q' :
      (G.map₂ (𝟙 (F.map₁ h)) ⊗ₜ G.map₂ (F.map₂ u)) ⟶
        (G.map₂ (F.map₂ (𝟙 h)) ⊗ₜ G.map₂ (F.map₂ u)) :=
    mU.map₂ (a := (G.map₁ (F.map₁ h), G.map₁ (F.map₁ g)))
      (b := (G.map₁ (F.map₁ h), G.map₁ (F.map₁ g'))) θG
  have hq : q = q' := by
    simp only [q, q', mU, θG, β, chiSrc, Pseudofunctor.comp_map₂',
      Pseudofunctor.prodMap_map₂, PrelaxFunctor.map₂_id]
    set_option backward.isDefEq.respectTransparency false in rfl
  rw [hq] at key
  have hpair :
      ((((G.homPf (F.obj a) (F.obj b)).map₂Iso (F.mapId₂ h) ≪≫
          G.mapId₂ (F.map₁ h)).symm.prod
        (Iso.refl (G.map₂ (F.map₂ u))))).hom = ηG ≫ θG := by
    ext <;> simp [ηG, θG]
  have hfactor :
      (compLeftTensorMapIdIso F G h u).hom = p.hom ≫ q' := by
    simp only [compLeftTensorMapIdIso, leftTensorMapIdIso, q', p, mU, θG,
      mapId₂, Pseudofunctor.map₂Iso_hom']
    rw [hpair]
    exact mU.map₂_comp
      (a := (G.map₁ (F.map₁ h), G.map₁ (F.map₁ g)))
      (b := (G.map₁ (F.map₁ h), G.map₁ (F.map₁ g'))) ηG θG
  rw [hfactor]
  simp only [comp_whiskerRight]
  change
    ((p.hom ▷ G.chiApp (F.map₁ h) (F.map₁ g')) ≫
      (q' ▷ G.chiApp (F.map₁ h) (F.map₁ g'))) ≫
        (G.chiNat (F.map₂ (𝟙 h)) (F.map₂ u)).hom = _
  rw [Category.assoc]
  have keyL := congrArg
    (fun z => (p.hom ▷ G.chiApp (F.map₁ h) (F.map₁ g')) ≫ z) key
  refine keyL.trans ?_
  unfold chiNatWhiskerLeft r p
  rw [htgt]
  unfold leftTensorMapIdIso
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  apply eq_of_heq
  rfl

set_option pp.universes false in
set_option pp.explicit false in
set_option pp.all false in
private lemma faceB (F : TrihomData S T) (G : TrihomData T U)
    {a b c : S} (h : a ⟶ b) {g g' : b ⟶ c} (u : g ⟶ g') :
    let j := (G.homPf (F.obj a) (F.obj c)).map₂Iso
      (leftTensorMapIdIso F h u)
    (j.hom ▷ G.map₂ (F.chiApp h g')) ≫
        (G.mapSquare (F.chiNat (𝟙 h) u)).hom =
      (G.mapSquare (F.chiNatWhiskerLeft h u)).hom := by
  dsimp only
  unfold mapSquare chiNatWhiskerLeft
  simp only [Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.map₂Iso_hom', whiskerRightIso_hom,
    PrelaxFunctor.map₂_comp, Category.assoc]
  rw [(G.homPf (F.obj a) (F.obj c)).map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  unfold leftTensorMapIdIso
  apply eq_of_heq
  rfl

set_option pp.universes false in
set_option pp.explicit false in
set_option pp.all false in
set_option maxHeartbeats 1000000 in
/-- Composite `χ` whisker-left naturality equals the two-factor pasting.

This pins `(comp F G).chiNatWhiskerLeft` to the pasting of
`G.chiNatWhiskerLeft` and `G.mapSquare (F.chiNatWhiskerLeft)`, isolating the
factorization without unfolding `compGamma` or `compDelta`. -/
lemma comp_chiNatWhiskerLeft (F : TrihomData S T)
    (G : TrihomData T U) {a b c : S} (h : a ⟶ b)
    {g g' : b ⟶ c} (u : g ⟶ g') :
    HEq ((comp F G).chiNatWhiskerLeft h u)
      (Bicategory.twoFactorNaturalityIso
        (G.chiNatWhiskerLeft (F.map₁ h) (F.map₂ u))
        (G.mapSquare (F.chiNatWhiskerLeft h u))) := by
  unfold chiNatWhiskerLeft
  rw! [TrihomData.comp_chiNat F G (𝟙 h) u]
  unfold compChiNatPasting
  rw! (castMode := .all) [comp_chiApp]
  simp only [comp_obj, comp_map₁, comp_map₂, mapId₂, comp_homPf,
    Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
  let k := compLeftTensorMapIdIso F G h u
  let j := (G.homPf (F.obj a) (F.obj c)).map₂Iso
    (leftTensorMapIdIso F h u)
  have key := Bicategory.twoFactorNaturalityIso_congr_source k j
    (G.chiNat (F.map₂ (𝟙 h)) (F.map₂ u))
    (G.chiNatWhiskerLeft (F.map₁ h) (F.map₂ u))
    (G.mapSquare (F.chiNat (𝟙 h) u))
    (G.mapSquare (F.chiNatWhiskerLeft h u))
    (faceA F G h u) (faceB F G h u)
  have keyIso := Iso.ext key
  dsimp only [k, compLeftTensorMapIdIso, mapId₂, TrihomData.map₁] at key
  dsimp only [k, compLeftTensorMapIdIso, mapId₂, TrihomData.map₁] at keyIso
  dsimp only [TrihomData.map₁]
  convert heq_of_eq keyIso using 1
  case e'_1 =>
    simp only [comp_chiApp]
    set_option backward.isDefEq.respectTransparency false in rfl
  case e'_2 =>
    let outer := whiskerRightIso (compLeftTensorMapIdIso F G h u)
      (G.chiApp (F.map₁ h) (F.map₁ g') ≫ G.map₂ (F.chiApp h g'))
    let n := Bicategory.twoFactorNaturalityIso
      (G.chiNat (F.map₂ (𝟙 h)) (F.map₂ u))
      (G.mapSquare (F.chiNat (𝟙 h) u))
    let Y := (G.map₂ (F.map₂ (𝟙 h)) ⊗ₜ G.map₂ (F.map₂ u)) ≫
      G.chiApp (F.map₁ h) (F.map₁ g') ≫ G.map₂ (F.chiApp h g')
    let Z := (G.chiApp (F.map₁ h) (F.map₁ g) ≫ G.map₂ (F.chiApp h g)) ≫
      G.map₂ (F.map₂ (𝟙 h ⊗ₜ u))
    let Z' := (comp F G).chiApp h g ≫ G.map₂ (F.map₂ (h ◁ₜ u))
    have hZ : Z = Z' := by
      dsimp only [Z, Z']
      rw [comp_chiApp]
      rfl
    set_option backward.isDefEq.respectTransparency false in
      change HEq
        (outer ≪≫ cast (congrArg (fun W => Y ≅ W) hZ) n)
        (outer ≪≫ n)
    exact isoTrans_cast_target hZ outer n
  case e'_4 =>
    unfold chiNatWhiskerLeft
    rfl

private def rightTensorMapIdIso (F : TrihomData S T) {a b c : S}
    {f f' : a ⟶ b} (u : f ⟶ f') (h : b ⟶ c) :
    (F.map₂ u ▷ₜ F.map₁ h) ≅
      (F.map₂ u ⊗ₜ F.map₂ (𝟙 h)) :=
  comp'.map₂Iso ((Iso.refl (F.map₂ u)).prod (F.mapId₂ h).symm)

private def compRightTensorMapIdIso (F : TrihomData S T) (G : TrihomData T U)
    {a b c : S} {f f' : a ⟶ b} (u : f ⟶ f') (h : b ⟶ c) :
    (G.map₂ (F.map₂ u) ▷ₜ G.map₁ (F.map₁ h)) ≅
      (G.map₂ (F.map₂ u) ⊗ₜ G.map₂ (F.map₂ (𝟙 h))) :=
  comp'.map₂Iso
    ((Iso.refl (G.map₂ (F.map₂ u))).prod
      (((G.homPf (F.obj b) (F.obj c)).map₂Iso (F.mapId₂ h) ≪≫
        G.mapId₂ (F.map₁ h)).symm))

set_option pp.universes false in
set_option pp.explicit false in
set_option pp.all false in
private lemma faceA_right (F : TrihomData S T) (G : TrihomData T U)
    {a b c : S} {f f' : a ⟶ b} (u : f ⟶ f') (h : b ⟶ c) :
    let k := compRightTensorMapIdIso F G u h
    let j := (G.homPf (F.obj a) (F.obj c)).map₂Iso
      (rightTensorMapIdIso F u h)
    (k.hom ▷ G.chiApp (F.map₁ f') (F.map₁ h)) ≫
        (G.chiNat (F.map₂ u) (F.map₂ (𝟙 h))).hom =
      (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ h)).hom ≫
        (G.chiApp (F.map₁ f) (F.map₁ h) ◁ j.hom) := by
  dsimp only
  let β : (F.map₂ u, 𝟙 (F.map₁ h)) ⟶
      (F.map₂ u, F.map₂ (𝟙 h)) :=
    (𝟙 (F.map₂ u), (F.mapId₂ h).inv)
  let p := rightTensorMapIdIso G (F.map₂ u) (F.map₁ h)
  let q := (chiSrc G.obj G.homPf (F.obj a) (F.obj b) (F.obj c)).map₂
    (a := (F.map₁ f, F.map₁ h))
    (b := (F.map₁ f', F.map₁ h))
    (f := (F.map₂ u, 𝟙 (F.map₁ h)))
    (g := (F.map₂ u, F.map₂ (𝟙 h))) β
  let r := (G.chiNat (F.map₂ u) (𝟙 (F.map₁ h))).hom ≫
    (G.chiApp (F.map₁ f) (F.map₁ h) ◁
      (chiTgt G.obj G.homPf (F.obj a) (F.obj b) (F.obj c)).map₂ β)
  have key := (G.chi (F.obj a) (F.obj b) (F.obj c)).hom.naturality_naturality
    (a := (F.map₁ f, F.map₁ h))
    (b := (F.map₁ f', F.map₁ h))
    (f := (F.map₂ u, 𝟙 (F.map₁ h)))
    (g := (F.map₂ u, F.map₂ (𝟙 h))) β
  change q ▷ G.chiApp (F.map₁ f') (F.map₁ h) ≫
      (G.chiNat (F.map₂ u) (F.map₂ (𝟙 h))).hom = r at key
  have htgt :
      (chiTgt G.obj G.homPf (F.obj a) (F.obj b) (F.obj c)).map₂ β =
        ((G.homPf (F.obj a) (F.obj c)).map₂Iso
          (rightTensorMapIdIso F u h)).hom := by
    rfl
  let mU := TricategoryStruct.comp' (a := G.obj (F.obj a))
    (b := G.obj (F.obj b)) (c := G.obj (F.obj c))
  let ηG :
      (G.map₂ (F.map₂ u), 𝟙 (G.map₁ (F.map₁ h))) ⟶
        (G.map₂ (F.map₂ u), G.map₂ (𝟙 (F.map₁ h))) :=
    (𝟙 (G.map₂ (F.map₂ u)), (G.mapId₂ (F.map₁ h)).inv)
  let θG :
      (G.map₂ (F.map₂ u), G.map₂ (𝟙 (F.map₁ h))) ⟶
        (G.map₂ (F.map₂ u), G.map₂ (F.map₂ (𝟙 h))) :=
    (𝟙 (G.map₂ (F.map₂ u)),
      (G.homPf (F.obj b) (F.obj c)).map₂ (F.mapId₂ h).inv)
  let q' :
      (G.map₂ (F.map₂ u) ⊗ₜ G.map₂ (𝟙 (F.map₁ h))) ⟶
        (G.map₂ (F.map₂ u) ⊗ₜ G.map₂ (F.map₂ (𝟙 h))) :=
    mU.map₂ (a := (G.map₁ (F.map₁ f), G.map₁ (F.map₁ h)))
      (b := (G.map₁ (F.map₁ f'), G.map₁ (F.map₁ h))) θG
  have hq : q = q' := by
    simp only [q, q', mU, θG, β, chiSrc, Pseudofunctor.comp_map₂',
      Pseudofunctor.prodMap_map₂, PrelaxFunctor.map₂_id]
    set_option backward.isDefEq.respectTransparency false in rfl
  rw [hq] at key
  have hpair :
      (((Iso.refl (G.map₂ (F.map₂ u))).prod
        (((G.homPf (F.obj b) (F.obj c)).map₂Iso (F.mapId₂ h) ≪≫
          G.mapId₂ (F.map₁ h)).symm))).hom = ηG ≫ θG := by
    ext <;> simp [ηG, θG]
  have hfactor :
      (compRightTensorMapIdIso F G u h).hom = p.hom ≫ q' := by
    simp only [compRightTensorMapIdIso, rightTensorMapIdIso, q', p, mU, θG,
      mapId₂, Pseudofunctor.map₂Iso_hom']
    rw [hpair]
    exact mU.map₂_comp
      (a := (G.map₁ (F.map₁ f), G.map₁ (F.map₁ h)))
      (b := (G.map₁ (F.map₁ f'), G.map₁ (F.map₁ h))) ηG θG
  rw [hfactor]
  simp only [comp_whiskerRight]
  change
    ((p.hom ▷ G.chiApp (F.map₁ f') (F.map₁ h)) ≫
      (q' ▷ G.chiApp (F.map₁ f') (F.map₁ h))) ≫
        (G.chiNat (F.map₂ u) (F.map₂ (𝟙 h))).hom = _
  rw [Category.assoc]
  have keyL := congrArg
    (fun z => (p.hom ▷ G.chiApp (F.map₁ f') (F.map₁ h)) ≫ z) key
  refine keyL.trans ?_
  unfold chiNatWhiskerRight r p
  rw [htgt]
  unfold rightTensorMapIdIso
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  apply eq_of_heq
  rfl

set_option pp.universes false in
set_option pp.explicit false in
set_option pp.all false in
private lemma faceB_right (F : TrihomData S T) (G : TrihomData T U)
    {a b c : S} {f f' : a ⟶ b} (u : f ⟶ f') (h : b ⟶ c) :
    let j := (G.homPf (F.obj a) (F.obj c)).map₂Iso
      (rightTensorMapIdIso F u h)
    (j.hom ▷ G.map₂ (F.chiApp f' h)) ≫
        (G.mapSquare (F.chiNat u (𝟙 h))).hom =
      (G.mapSquare (F.chiNatWhiskerRight u h)).hom := by
  dsimp only
  unfold mapSquare chiNatWhiskerRight
  simp only [Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.map₂Iso_hom', whiskerRightIso_hom,
    PrelaxFunctor.map₂_comp, Category.assoc]
  rw [(G.homPf (F.obj a) (F.obj c)).map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  unfold rightTensorMapIdIso
  apply eq_of_heq
  rfl

set_option pp.universes false in
set_option pp.explicit false in
set_option pp.all false in
set_option maxHeartbeats 1000000 in
lemma comp_chiNatWhiskerRight (F : TrihomData S T)
    (G : TrihomData T U) {a b c : S} {f f' : a ⟶ b}
    (u : f ⟶ f') (h : b ⟶ c) :
    HEq ((comp F G).chiNatWhiskerRight u h)
      (Bicategory.twoFactorNaturalityIso
        (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ h))
        (G.mapSquare (F.chiNatWhiskerRight u h))) := by
  unfold chiNatWhiskerRight
  rw! [TrihomData.comp_chiNat F G u (𝟙 h)]
  unfold compChiNatPasting
  rw! (castMode := .all) [comp_chiApp]
  simp only [comp_obj, comp_map₁, comp_map₂, mapId₂, comp_homPf,
    Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
  let k := compRightTensorMapIdIso F G u h
  let j := (G.homPf (F.obj a) (F.obj c)).map₂Iso
    (rightTensorMapIdIso F u h)
  have key := Bicategory.twoFactorNaturalityIso_congr_source k j
    (G.chiNat (F.map₂ u) (F.map₂ (𝟙 h)))
    (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ h))
    (G.mapSquare (F.chiNat u (𝟙 h)))
    (G.mapSquare (F.chiNatWhiskerRight u h))
    (faceA_right F G u h) (faceB_right F G u h)
  have keyIso := Iso.ext key
  dsimp only [k, compRightTensorMapIdIso, mapId₂, TrihomData.map₁] at key
  dsimp only [k, compRightTensorMapIdIso, mapId₂, TrihomData.map₁] at keyIso
  dsimp only [TrihomData.map₁]
  convert heq_of_eq keyIso using 1
  case e'_1 =>
    simp only [comp_chiApp]
    set_option backward.isDefEq.respectTransparency false in rfl
  case e'_2 =>
    let outer := whiskerRightIso (compRightTensorMapIdIso F G u h)
      (G.chiApp (F.map₁ f') (F.map₁ h) ≫ G.map₂ (F.chiApp f' h))
    let n := Bicategory.twoFactorNaturalityIso
      (G.chiNat (F.map₂ u) (F.map₂ (𝟙 h)))
      (G.mapSquare (F.chiNat u (𝟙 h)))
    let Y := (G.map₂ (F.map₂ u) ⊗ₜ G.map₂ (F.map₂ (𝟙 h))) ≫
      G.chiApp (F.map₁ f') (F.map₁ h) ≫ G.map₂ (F.chiApp f' h)
    let Z := (G.chiApp (F.map₁ f) (F.map₁ h) ≫ G.map₂ (F.chiApp f h)) ≫
      G.map₂ (F.map₂ (u ▷ₜ h))
    let Z' := (comp F G).chiApp f h ≫ G.map₂ (F.map₂ (u ▷ₜ h))
    have hZ : Z = Z' := by
      dsimp only [Z, Z']
      rw [comp_chiApp]
      rfl
    set_option backward.isDefEq.respectTransparency false in
      change HEq
        (outer ≪≫ cast (congrArg (fun W => Y ≅ W) hZ) n)
        (outer ≪≫ n)
    exact isoTrans_cast_target hZ outer n
  case e'_4 =>
    unfold chiNatWhiskerRight
    rfl

end TrihomData

end Tricategory

end CategoryTheory
