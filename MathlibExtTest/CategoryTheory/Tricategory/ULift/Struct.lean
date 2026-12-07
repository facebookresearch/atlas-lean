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

import MathlibExt.CategoryTheory.Bicategory.ULift.Biequivalence
import MathlibExt.CategoryTheory.Tricategory.ULift.Struct
import Batteries.Tactic.Lint

/-!
# Public clients of the independent universe-lift APIs

The clients use six independently quantified bicategory levels and eight
independently quantified tricategory structure levels. They retain arbitrary
cells, complete weak coherence and both complete comparison isomorphisms;
no private producer implementation or new global instance occurs here.
-/

namespace CategoryTheory.Bicategory

open CategoryTheory
open scoped Bicategory

attribute [local instance] uliftCategory

universe wFresh vFresh uFresh wLiftFresh vLiftFresh uLiftFresh

/- The one- and two-cell types both use their own genuinely independent lift level. -/
example (B : Type uFresh) (b : Bicategory.{wFresh, vFresh} B)
    (a c : ULift.{uLiftFresh} B) :
    let oldHom := @Quiver.Hom B b.toCategoryStruct.toQuiver a.down c.down
    let lifted := universeLiftBicategory.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
    let newHom := @Quiver.Hom (ULift.{uLiftFresh} B)
      lifted.toCategoryStruct.toQuiver a c
    newHom = ULiftHom.{wLiftFresh} (ULift.{vLiftFresh} oldHom) ∧
      ∀ f g : newHom,
      @Quiver.Hom newHom (@Bicategory.homCategory _ lifted a c).toCategoryStruct.toQuiver f g =
        ULift.{wLiftFresh} (@Quiver.Hom oldHom
          (@Bicategory.homCategory B b a.down c.down).toCategoryStruct.toQuiver
          f.objDown.down g.objDown.down) := by
  exact ⟨rfl, fun _ _ => rfl⟩

/- Preserve BOTH components of all three weak coherence Isos. -/
example (B : Type uFresh) (b : Bicategory.{wFresh, vFresh} B) :
    letI : Bicategory.{wFresh, vFresh} B := b
    letI : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
        (ULift.{uLiftFresh} B) :=
      universeLiftBicategory.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b
    ∀ (a c d e : ULift.{uLiftFresh} B) (f : a ⟶ c) (g : c ⟶ d) (h : d ⟶ e),
      (α_ f g h).hom.down = (α_ f.objDown.down g.objDown.down h.objDown.down).hom ∧
      (α_ f g h).inv.down = (α_ f.objDown.down g.objDown.down h.objDown.down).inv ∧
      (λ_ f).hom.down = (λ_ f.objDown.down).hom ∧
      (λ_ f).inv.down = (λ_ f.objDown.down).inv ∧
      (ρ_ f).hom.down = (ρ_ f.objDown.down).hom ∧
      (ρ_ f).inv.down = (ρ_ f.objDown.down).inv := by
  let : Bicategory.{wFresh, vFresh} B := b
  let : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
      (ULift.{uLiftFresh} B) :=
    universeLiftBicategory.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
  intro a c d e f g h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/- The actual native up/down maps recover objects, one-cells and arbitrary two-cells. -/
example (B : Type uFresh) (b : Bicategory.{wFresh, vFresh} B) :
    letI : Bicategory.{wFresh, vFresh} B := b
    letI : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
        (ULift.{uLiftFresh} B) :=
      universeLiftBicategory.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b
    ∀ (a c : B) (f g : a ⟶ c) (η : f ⟶ g),
    let U := universeLiftUp.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
    let D := universeLiftDown.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
    D.obj (U.obj a) = a ∧ D.map (U.map f) = f ∧ D.map₂ (U.map₂ η) = η ∧
      U.map₂ η = ULift.up η := by
  let : Bicategory.{wFresh, vFresh} B := b
  let : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
      (ULift.{uLiftFresh} B) :=
    universeLiftBicategory.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
  intro a c f g η
  exact ⟨rfl, rfl, rfl, rfl⟩

/- Constraint identities belong to the lift MAP, not to the original weak bicategory. -/
example (B : Type uFresh) (b : Bicategory.{wFresh, vFresh} B) :
    letI : Bicategory.{wFresh, vFresh} B := b
    letI : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
        (ULift.{uLiftFresh} B) :=
      universeLiftBicategory.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b
    ∀ (a c d : B) (f : a ⟶ c) (g : c ⟶ d),
    let U := universeLiftUp.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
    (U.mapId a).hom = 𝟙 (U.map (𝟙 a)) ∧
      (U.mapId a).inv = 𝟙 (𝟙 (U.obj a)) ∧
      (U.mapComp f g).hom = 𝟙 (U.map (f ≫ g)) ∧
      (U.mapComp f g).inv = 𝟙 (U.map f ≫ U.map g) := by
  let : Bicategory.{wFresh, vFresh} B := b
  let : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
      (ULift.{uLiftFresh} B) :=
    universeLiftBicategory.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
  intro a c d f g
  exact ⟨rfl, rfl, rfl, rfl⟩

/- Both faithful hom actions use precisely the two constructed native pseudofunctors. -/
example (B : Type uFresh) (b : Bicategory.{wFresh, vFresh} B) :
    letI : Bicategory.{wFresh, vFresh} B := b
    letI : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
        (ULift.{uLiftFresh} B) :=
      universeLiftBicategory.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b
    (∀ a c : B, Functor.Faithful
      ((universeLiftUp.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b).toPrelaxFunctor.mapFunctor a c)) ∧
    (∀ a c : ULift.{uLiftFresh} B, Functor.Faithful
      ((universeLiftDown.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b).toPrelaxFunctor.mapFunctor a c)) :=
  ⟨universeLiftUp_locallyFaithful.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b,
    universeLiftDown_locallyFaithful.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b⟩

universe wOldRound vOldRound uOldRound wOldLift vOldLift uOldLift

-- Full native equality at six genuinely independent source/lift universes.
example (B : Type uOldRound) (b : Bicategory.{wOldRound, vOldRound} B) :
    let bL : Bicategory.{max wOldRound wOldLift, max vOldRound vOldLift}
        (ULift.{uOldLift} B) :=
      universeLiftBicategory.{wOldRound, vOldRound, uOldRound,
        wOldLift, vOldLift, uOldLift} B b
    @Pseudofunctor.comp B b (ULift.{uOldLift} B) bL B b
        (universeLiftUp.{wOldRound, vOldRound, uOldRound,
          wOldLift, vOldLift, uOldLift} B b)
        (universeLiftDown.{wOldRound, vOldRound, uOldRound,
          wOldLift, vOldLift, uOldLift} B b) =
      @Pseudofunctor.id B b :=
  universeLiftUp_comp_down.{wOldRound, vOldRound, uOldRound,
    wOldLift, vOldLift, uOldLift} B b

-- Project complete dependent Iso fields only after the proved record rewrite.
example (B : Type uOldRound) (b : Bicategory.{wOldRound, vOldRound} B) :
    letI : Bicategory.{wOldRound, vOldRound} B := b
    letI : Bicategory.{max wOldRound wOldLift, max vOldRound vOldLift}
        (ULift.{uOldLift} B) :=
      universeLiftBicategory.{wOldRound, vOldRound, uOldRound,
        wOldLift, vOldLift, uOldLift} B b
    let U := universeLiftUp.{wOldRound, vOldRound, uOldRound,
      wOldLift, vOldLift, uOldLift} B b
    let D := universeLiftDown.{wOldRound, vOldRound, uOldRound,
      wOldLift, vOldLift, uOldLift} B b
    ∀ (a c d : B) (f : a ⟶ c) (g : c ⟶ d),
      HEq ((U.comp D).mapId a) ((Pseudofunctor.id B).mapId a) ∧
        HEq ((U.comp D).mapComp f g) ((Pseudofunctor.id B).mapComp f g) := by
  let : Bicategory.{wOldRound, vOldRound} B := b
  let : Bicategory.{max wOldRound wOldLift, max vOldRound vOldLift}
      (ULift.{uOldLift} B) :=
    universeLiftBicategory.{wOldRound, vOldRound, uOldRound,
      wOldLift, vOldLift, uOldLift} B b
  dsimp only
  intro a c d f g
  have h := universeLiftUp_comp_down.{wOldRound, vOldRound, uOldRound,
    wOldLift, vOldLift, uOldLift} B b
  dsimp only at h
  rw [h]
  exact ⟨HEq.rfl, HEq.rfl⟩

universe wReverse vReverse uReverse wReverseLift vReverseLift uReverseLift

-- Complete lifted-parent equality, with six independent source/lift levels.
example (B : Type uReverse) (b : Bicategory.{wReverse, vReverse} B) :
    let bL : Bicategory.{max wReverse wReverseLift, max vReverse vReverseLift}
        (ULift.{uReverseLift} B) :=
      universeLiftBicategory.{wReverse, vReverse, uReverse,
        wReverseLift, vReverseLift, uReverseLift} B b
    @Pseudofunctor.comp (ULift.{uReverseLift} B) bL B b
        (ULift.{uReverseLift} B) bL
        (universeLiftDown.{wReverse, vReverse, uReverse,
          wReverseLift, vReverseLift, uReverseLift} B b)
        (universeLiftUp.{wReverse, vReverse, uReverse,
          wReverseLift, vReverseLift, uReverseLift} B b) =
      @Pseudofunctor.id (ULift.{uReverseLift} B) bL :=
  universeLiftDown_comp_up.{wReverse, vReverse, uReverse,
    wReverseLift, vReverseLift, uReverseLift} B b

-- Both complete dependent comparison Isos follow from the actual record equality.
example (B : Type uReverse) (b : Bicategory.{wReverse, vReverse} B) :
    letI : Bicategory.{wReverse, vReverse} B := b
    letI : Bicategory.{max wReverse wReverseLift, max vReverse vReverseLift}
        (ULift.{uReverseLift} B) :=
      universeLiftBicategory.{wReverse, vReverse, uReverse,
        wReverseLift, vReverseLift, uReverseLift} B b
    let U := universeLiftUp.{wReverse, vReverse, uReverse,
      wReverseLift, vReverseLift, uReverseLift} B b
    let D := universeLiftDown.{wReverse, vReverse, uReverse,
      wReverseLift, vReverseLift, uReverseLift} B b
    ∀ (a c d : ULift.{uReverseLift} B) (f : a ⟶ c) (g : c ⟶ d),
      HEq ((D.comp U).mapId a)
          ((Pseudofunctor.id (ULift.{uReverseLift} B)).mapId a) ∧
        HEq ((D.comp U).mapComp f g)
          ((Pseudofunctor.id (ULift.{uReverseLift} B)).mapComp f g) := by
  let : Bicategory.{wReverse, vReverse} B := b
  let : Bicategory.{max wReverse wReverseLift, max vReverse vReverseLift}
      (ULift.{uReverseLift} B) :=
    universeLiftBicategory.{wReverse, vReverse, uReverse,
      wReverseLift, vReverseLift, uReverseLift} B b
  dsimp only
  intro a c d f g
  have h := universeLiftDown_comp_up.{wReverse, vReverse, uReverse,
    wReverseLift, vReverseLift, uReverseLift} B b
  dsimp only at h
  rw [h]
  exact ⟨HEq.rfl, HEq.rfl⟩

/- A complete native up criterion at all six independent source/lift levels. -/
example (B : Type uFresh) (b : Bicategory.{wFresh, vFresh} B) :
    letI : Bicategory.{wFresh, vFresh} B := b
    letI : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
        (ULift.{uLiftFresh} B) :=
      universeLiftBicategory.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b
    (universeLiftUp.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b).IsBiequivalence :=
  universeLiftUp_isBiequivalence.{wFresh, vFresh, uFresh,
    wLiftFresh, vLiftFresh, uLiftFresh} B b

/- A complete native down criterion, not a faithful comparison graph. -/
example (B : Type uFresh) (b : Bicategory.{wFresh, vFresh} B) :
    letI : Bicategory.{wFresh, vFresh} B := b
    letI : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
        (ULift.{uLiftFresh} B) :=
      universeLiftBicategory.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b
    (universeLiftDown.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b).IsBiequivalence :=
  universeLiftDown_isBiequivalence.{wFresh, vFresh, uFresh,
    wLiftFresh, vLiftFresh, uLiftFresh} B b

/- The existing decomposition keeps all three local obligations
AND global biessential surjectivity. -/
example (B : Type uFresh) (b : Bicategory.{wFresh, vFresh} B) :
    letI : Bicategory.{wFresh, vFresh} B := b
    letI : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
        (ULift.{uLiftFresh} B) :=
      universeLiftBicategory.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b
    let U := universeLiftUp.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
    let D := universeLiftDown.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
    (U.IsLocalBiequivalence ∧ U.IsBiessentiallySurjective) ∧
      (D.IsLocalBiequivalence ∧ D.IsBiessentiallySurjective) := by
  let : Bicategory.{wFresh, vFresh} B := b
  let : Bicategory.{max wFresh wLiftFresh, max vFresh vLiftFresh}
      (ULift.{uLiftFresh} B) :=
    universeLiftBicategory.{wFresh, vFresh, uFresh,
      wLiftFresh, vLiftFresh, uLiftFresh} B b
  let U := universeLiftUp.{wFresh, vFresh, uFresh,
    wLiftFresh, vLiftFresh, uLiftFresh} B b
  let D := universeLiftDown.{wFresh, vFresh, uFresh,
    wLiftFresh, vLiftFresh, uLiftFresh} B b
  exact ⟨(Pseudofunctor.isBiequivalence_iff U).mp
      (universeLiftUp_isBiequivalence.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b),
    (Pseudofunctor.isBiequivalence_iff D).mp
      (universeLiftDown_isBiequivalence.{wFresh, vFresh, uFresh,
        wLiftFresh, vLiftFresh, uLiftFresh} B b)⟩

end CategoryTheory.Bicategory

namespace CategoryTheory.TricategoryStruct

open Bicategory

universe xFresh wFresh vFresh uFresh xLiftFresh wLiftFresh vLiftFresh uLiftFresh

/- All three cell types use their own lift axes, with a genuinely lifted outer object type. -/
example (T : Type uFresh) (t : TricategoryStruct.{xFresh, wFresh, vFresh, uFresh} T)
    (a b : ULift.{uLiftFresh} T) :
    let s := universeLift.{xFresh, wFresh, vFresh, uFresh,
      xLiftFresh, wLiftFresh, vLiftFresh, uLiftFresh} T t
    let H := @Quiver.Hom T t.toQuiver a.down b.down
    let bH := @TricategoryStruct.homBicategory T t a.down b.down
    let LH := @Quiver.Hom (ULift.{uLiftFresh} T) s.toQuiver a b
    let bL := @TricategoryStruct.homBicategory (ULift.{uLiftFresh} T) s a b
    LH = ULift.{vLiftFresh} H ∧
      ∀ f g : LH,
      let H2 := @Quiver.Hom H bH.toCategoryStruct.toQuiver f.down g.down
      let LH2 := @Quiver.Hom LH bL.toCategoryStruct.toQuiver f g
      LH2 = ULiftHom.{xLiftFresh} (ULift.{wLiftFresh} H2) ∧
        ∀ η θ : LH2,
        @Quiver.Hom LH2 (@Bicategory.homCategory LH bL f g).toCategoryStruct.toQuiver η θ =
          ULift.{xLiftFresh} (@Quiver.Hom H2
            (@Bicategory.homCategory H bH f.down g.down).toCategoryStruct.toQuiver
            η.objDown.down θ.objDown.down) := by
  exact ⟨rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

/- Actual identity and tensor actions on arbitrary one-, two- and three-cells. -/
example (T : Type uFresh) (t : TricategoryStruct.{xFresh, wFresh, vFresh, uFresh} T) :
    let s := universeLift.{xFresh, wFresh, vFresh, uFresh,
      xLiftFresh, wLiftFresh, vLiftFresh, uLiftFresh} T t
    letI : TricategoryStruct.{max xFresh xLiftFresh, max wFresh wLiftFresh,
        max vFresh vLiftFresh, max uFresh uLiftFresh} (ULift.{uLiftFresh} T) := s
    ∀ (a b c : ULift.{uLiftFresh} T) (X Y : (a ⟶ b) × (b ⟶ c))
      (f g : X ⟶ Y) (Γ : f ⟶ g),
    let H1 := @Quiver.Hom T t.toQuiver a.down b.down
    let H2 := @Quiver.Hom T t.toQuiver b.down c.down
    let b1 := @TricategoryStruct.homBicategory T t a.down b.down
    let b2 := @TricategoryStruct.homBicategory T t b.down c.down
    let P0 := H1 × H2
    let p0 := @Bicategory.prod H1 b1 H2 b2
    let X0 : P0 := (X.1.down, X.2.down)
    let Y0 : P0 := (Y.1.down, Y.2.down)
    let f0 : @Quiver.Hom P0 p0.toCategoryStruct.toQuiver X0 Y0 :=
      (f.1.objDown.down, f.2.objDown.down)
    let g0 : @Quiver.Hom P0 p0.toCategoryStruct.toQuiver X0 Y0 :=
      (g.1.objDown.down, g.2.objDown.down)
    let Γ0 : @Quiver.Hom (@Quiver.Hom P0 p0.toCategoryStruct.toQuiver X0 Y0)
        (@Bicategory.homCategory P0 p0 X0 Y0).toCategoryStruct.toQuiver f0 g0 :=
      (Γ.1.down, Γ.2.down)
    let K := @TricategoryStruct.comp' T t a.down b.down c.down
    let KL := @TricategoryStruct.comp' (ULift.{uLiftFresh} T) s a b c
    (@TricategoryStruct.id' (ULift.{uLiftFresh} T) s a).down =
        @TricategoryStruct.id' T t a.down ∧
      (KL.obj X).down = K.obj X0 ∧
      (KL.map f).objDown.down = K.map f0 ∧
      (KL.map₂ Γ).down = K.map₂ Γ0 :=
  fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩

/- Both whole weak constraint Isos retain every down-product/original/up factor. -/
example (T : Type uFresh) (t : TricategoryStruct.{xFresh, wFresh, vFresh, uFresh} T)
    (a b c : ULift.{uLiftFresh} T) :
    let s := universeLift.{xFresh, wFresh, vFresh, uFresh,
      xLiftFresh, wLiftFresh, vLiftFresh, uLiftFresh} T t
    let H (d e : ULift.{uLiftFresh} T) := @Quiver.Hom T t.toQuiver d.down e.down
    let bH (d e : ULift.{uLiftFresh} T) :=
      @TricategoryStruct.homBicategory T t d.down e.down
    let LH (d e : ULift.{uLiftFresh} T) := ULift.{vLiftFresh} (H d e)
    let bL (d e : ULift.{uLiftFresh} T) :=
      Bicategory.universeLiftBicategory.{xFresh, wFresh, vFresh,
        xLiftFresh, wLiftFresh, vLiftFresh} (H d e) (bH d e)
    let D (d e : ULift.{uLiftFresh} T) :=
      Bicategory.universeLiftDown.{xFresh, wFresh, vFresh,
        xLiftFresh, wLiftFresh, vLiftFresh} (H d e) (bH d e)
    let U := Bicategory.universeLiftUp.{xFresh, wFresh, vFresh,
      xLiftFresh, wLiftFresh, vLiftFresh} (H a c) (bH a c)
    let pL := @Bicategory.prod (LH a b) (bL a b) (LH b c) (bL b c)
    let DP := @Pseudofunctor.prodMap
      (LH a b) (bL a b) (LH b c) (bL b c) (H a b) (bH a b) (H b c) (bH b c)
      (D a b) (D b c)
    let K := @TricategoryStruct.comp' T t a.down b.down c.down
    let KL := @TricategoryStruct.comp' (ULift.{uLiftFresh} T) s a b c
    ∀ (X Y Z : LH a b × LH b c)
      (f : @Quiver.Hom (LH a b × LH b c) pL.toCategoryStruct.toQuiver X Y)
      (g : @Quiver.Hom (LH a b × LH b c) pL.toCategoryStruct.toQuiver Y Z),
    KL.mapId X =
        U.map₂Iso (K.map₂Iso (DP.mapId X) ≪≫ K.mapId (DP.obj X)) ≪≫
          U.mapId (K.obj (DP.obj X)) ∧
      KL.mapComp f g =
        U.map₂Iso (K.map₂Iso (DP.mapComp f g) ≪≫ K.mapComp (DP.map f) (DP.map g)) ≪≫
          U.mapComp (K.map (DP.map f)) (K.map (DP.map g)) :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

universe xTensor wTensor vTensor uTensor xTensorLift wTensorLift vTensorLift uTensorLift

-- Complete actual tensor value equality at eight independent levels.
example (T : Type uTensor) (t : TricategoryStruct.{xTensor, wTensor, vTensor, uTensor} T)
    (a b c : ULift.{uTensorLift} T) :
    let H (d e : ULift.{uTensorLift} T) := @Quiver.Hom T t.toQuiver d.down e.down
    let bH (d e : ULift.{uTensorLift} T) := @TricategoryStruct.homBicategory T t d.down e.down
    let LH (d e : ULift.{uTensorLift} T) := ULift.{vTensorLift} (H d e)
    let bL (d e : ULift.{uTensorLift} T) :=
      Bicategory.universeLiftBicategory.{xTensor, wTensor, vTensor,
        xTensorLift, wTensorLift, vTensorLift} (H d e) (bH d e)
    let U (d e : ULift.{uTensorLift} T) :=
      Bicategory.universeLiftUp.{xTensor, wTensor, vTensor,
        xTensorLift, wTensorLift, vTensorLift} (H d e) (bH d e)
    let p0 := @Bicategory.prod (H a b) (bH a b) (H b c) (bH b c)
    let pL := @Bicategory.prod (LH a b) (bL a b) (LH b c) (bL b c)
    let UP := @Pseudofunctor.prodMap
      (H a b) (bH a b) (H b c) (bH b c) (LH a b) (bL a b) (LH b c) (bL b c)
      (U a b) (U b c)
    let K := @TricategoryStruct.comp' T t a.down b.down c.down
    let KL := @TricategoryStruct.comp' (ULift.{uTensorLift} T)
      (universeLift.{xTensor, wTensor, vTensor, uTensor,
        xTensorLift, wTensorLift, vTensorLift, uTensorLift} T t) a b c
    @Pseudofunctor.comp (H a b × H b c) p0 (LH a b × LH b c) pL
        (LH a c) (bL a c) UP KL =
      @Pseudofunctor.comp (H a b × H b c) p0 (H a c) (bH a c)
        (LH a c) (bL a c) K (U a c) :=
  universeLift_tensor_up.{xTensor, wTensor, vTensor, uTensor,
    xTensorLift, wTensorLift, vTensorLift, uTensorLift} T t a b c

-- Compare both entire constraint Isos only after the proved full-value rewrite.
example (T : Type uTensor) (t : TricategoryStruct.{xTensor, wTensor, vTensor, uTensor} T)
    (a b c : ULift.{uTensorLift} T) :
    let H (d e : ULift.{uTensorLift} T) := @Quiver.Hom T t.toQuiver d.down e.down
    let bH (d e : ULift.{uTensorLift} T) := @TricategoryStruct.homBicategory T t d.down e.down
    let LH (d e : ULift.{uTensorLift} T) := ULift.{vTensorLift} (H d e)
    let bL (d e : ULift.{uTensorLift} T) :=
      Bicategory.universeLiftBicategory.{xTensor, wTensor, vTensor,
        xTensorLift, wTensorLift, vTensorLift} (H d e) (bH d e)
    let U (d e : ULift.{uTensorLift} T) :=
      Bicategory.universeLiftUp.{xTensor, wTensor, vTensor,
        xTensorLift, wTensorLift, vTensorLift} (H d e) (bH d e)
    let P0 := H a b × H b c
    let p0 := @Bicategory.prod (H a b) (bH a b) (H b c) (bH b c)
    let pL := @Bicategory.prod (LH a b) (bL a b) (LH b c) (bL b c)
    let UP := @Pseudofunctor.prodMap
      (H a b) (bH a b) (H b c) (bH b c) (LH a b) (bL a b) (LH b c) (bL b c)
      (U a b) (U b c)
    let K := @TricategoryStruct.comp' T t a.down b.down c.down
    let KL := @TricategoryStruct.comp' (ULift.{uTensorLift} T)
      (universeLift.{xTensor, wTensor, vTensor, uTensor,
        xTensorLift, wTensorLift, vTensorLift, uTensorLift} T t) a b c
    let F := @Pseudofunctor.comp P0 p0 (LH a b × LH b c) pL (LH a c) (bL a c) UP KL
    let G := @Pseudofunctor.comp P0 p0 (H a c) (bH a c) (LH a c) (bL a c) K (U a c)
    letI : Bicategory.{xTensor, wTensor} P0 := p0
    ∀ (X Y Z : P0) (f : X ⟶ Y) (g : Y ⟶ Z),
      HEq (F.mapId X) (G.mapId X) ∧ HEq (F.mapComp f g) (G.mapComp f g) := by
  let H (d e : ULift.{uTensorLift} T) := @Quiver.Hom T t.toQuiver d.down e.down
  let bH (d e : ULift.{uTensorLift} T) := @TricategoryStruct.homBicategory T t d.down e.down
  let : Bicategory.{xTensor, wTensor} (H a b × H b c) :=
    @Bicategory.prod (H a b) (bH a b) (H b c) (bH b c)
  dsimp only
  intro X Y Z f g
  have h := universeLift_tensor_up.{xTensor, wTensor, vTensor, uTensor,
    xTensorLift, wTensorLift, vTensorLift, uTensorLift} T t a b c
  dsimp only at h
  rw [h]
  exact ⟨HEq.rfl, HEq.rfl⟩

end CategoryTheory.TricategoryStruct

namespace CategoryTheory

#print axioms Bicategory.universeLiftBicategory
#print axioms Bicategory.universeLiftUp
#print axioms Bicategory.universeLiftDown
#print axioms Bicategory.universeLiftUp_locallyFaithful
#print axioms Bicategory.universeLiftDown_locallyFaithful
#print axioms Bicategory.universeLiftUp_comp_down
#print axioms Bicategory.universeLiftDown_comp_up
#print axioms Bicategory.universeLiftUp_isBiequivalence
#print axioms Bicategory.universeLiftDown_isBiequivalence
#print axioms TricategoryStruct.universeLift
#print axioms TricategoryStruct.universeLift_tensor_up

run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[``Bicategory.universeLiftBicategory,
    ``Bicategory.universeLiftUp, ``Bicategory.universeLiftDown,
    ``Bicategory.universeLiftUp_locallyFaithful, ``Bicategory.universeLiftDown_locallyFaithful,
    ``Bicategory.universeLiftUp_comp_down, ``Bicategory.universeLiftDown_comp_up,
    ``Bicategory.universeLiftUp_isBiequivalence, ``Bicategory.universeLiftDown_isBiequivalence,
    ``TricategoryStruct.universeLift, ``TricategoryStruct.universeLift_tensor_up]
  if declarations.size != 11 || declarations.toList.eraseDups.length != 11 then
    throwError "universe-lift public API audit requires eleven distinct declarations"
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"universe-lift public API audit: names={declarations.size}"

end CategoryTheory
