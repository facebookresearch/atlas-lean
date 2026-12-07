/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChange
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Basic

/-!
The changed base is `ZMod 64` over `ZMod 16`. The two old factors are `ZMod 512`,
with cubic-zero pairs whose mixed products are `128` and `256`. With no factors,
the actual original base-change map still reads `(24, 16) ↦ (8, 0)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackBaseChangeTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev B := ZMod 64
private abbrev R := ZMod 512
private abbrev T := 𝟙_ Type
private abbrev D (X : Type) [CommRing X] := higherInfinitesimalsTuple X 2 2
private abbrev factRed : R →+* A := ZMod.castHom (by decide : 16 ∣ 512) A
private abbrev baseRed : B →+* A := ZMod.castHom (by decide : 16 ∣ 64) A

private def internal {X Y : Type} [CommRing X] [CommRing Y] (r : X →+* Y) :
    CommRingObjCat.mk X ⟶ CommRingObjCat.mk Y where
  hom := ↾fun x ↦ r x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_mul ab.1 ab.2) }

private abbrev carrier := CommRingCat.pullbackCone (CommRingCat.ofHom factRed)
  (CommRingCat.ofHom baseRed)
private abbrev S : Type := carrier.pt
private abbrev f {J : Type} (_ : J) := internal factRed
private abbrev g := internal baseRed
private abbrev a {J : Type} (_ : J) := internal carrier.fst.hom
private abbrev d {J : Type} (_ : J) := internal carrier.snd.hom
private theorem square {J : Type} (j : J) : (a j).hom ≫ (f j).hom = (d j).hom ≫ g.hom :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property
private def binLimit {J : Type} (j : J) :
    IsLimit (PullbackCone.mk (a j).hom (d j).hom (square j)) :=
  (Types.pullbackLimitCone (f j).hom g.hom).isLimit

private abbrev fs {J : Type} (j : J) := map 2 2 (f j)
private abbrev ds {J : Type} (j : J) := map 2 2 (d j)
private abbrev old (J : Type) : WidePullbackCone (fs (J := J)) :=
  limit.cone (WidePullbackShape.wideCospan (D A) (fun _ : J ↦ D R) fs)
private abbrev changed (J : Type) : WidePullbackCone (ds (J := J)) :=
  limit.cone (WidePullbackShape.wideCospan (D B) (fun _ : J ↦ D S) ds)
private abbrev original (J : Type) := limit.isLimit (WidePullbackShape.wideCospan (D A)
  (fun _ : J ↦ D R) fs)
private abbrev shifted (J : Type) := limit.isLimit (WidePullbackShape.wideCospan (D B)
  (fun _ : J ↦ D S) ds)
private abbrev comparison (J : Type) :
    (changed J).pt ≅ pullback (old J).base (map 2 2 g) :=
  widePullbackTupleBaseChangeIso 2 2 f g a d square binLimit (old J) (original J)
    (changed J) (shifted J)

private def point {X : Type} [CommRing X] (values : Fin 2 → X)
    (cubic : ∀ i j k, values i * values j * values k = 0) : T ⟶ D X :=
  lift X 2 2 (fun i ↦ ↾fun _ ↦ values i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ cubic (word 0) (word 1) (word 2)))

private theorem pointCoord {X : Type} [CommRing X] (values : Fin 2 → X)
    (cubic : ∀ i j k, values i * values j * values k = 0) (j : Fin 2) :
    (point values cubic ≫ coord X 2 2 j) PUnit.unit = values j :=
  ConcreteCategory.congr_hom (lift_coord X 2 2 _ _ j) PUnit.unit

private def oldBase : Fin 2 → A := ![8, 0]
private def newBase : Fin 2 → B := ![24, 16]
private theorem oldCubic : ∀ i j k, oldBase i * oldBase j * oldBase k = 0 := by decide
private theorem newCubic : ∀ i j k, newBase i * newBase j * newBase k = 0 := by decide
private theorem baseReduction : ∀ i, baseRed (newBase i) = oldBase i := by decide
private def factor (j : Bool) : Fin 2 → R := if j then ![24, 32] else ![8, 16]
private theorem factorCubic : ∀ j i l m, factor j i * factor j l * factor j m = 0 := by decide
private theorem factorReduction : ∀ j i, factRed (factor j i) = oldBase i := by decide
private abbrev xBase := point oldBase oldCubic
private abbrev yBase := point newBase newCubic

section Points

variable {J : Type} (labels : J → Bool)

private def paired (j : J) (i : Fin 2) : S :=
  ⟨(factor (labels j) i, newBase i),
    (factorReduction (labels j) i).trans (baseReduction i).symm⟩

private theorem pairedCubic (j : J) (i l m : Fin 2) :
    paired labels j i * paired labels j l * paired labels j m = 0 :=
  Subtype.ext (Prod.ext (factorCubic (labels j) i l m) (newCubic i l m))

private def yFactor (j : J) : T ⟶ D S := point (paired labels j) (pairedCubic labels j)
private def xFactor (j : J) : T ⟶ D R := point (factor (labels j)) (factorCubic (labels j))

private theorem oldOver (j : J) : xFactor labels j ≫ fs j = xBase := by
  apply hom_ext A 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro x
  cases x
  rw [Category.assoc, map_coord 2 2 (f j), ← Category.assoc]
  change factRed ((xFactor labels j ≫ coord R 2 2 i) PUnit.unit) = _
  rw [xFactor, pointCoord, pointCoord]
  exact factorReduction (labels j) i

private theorem newOver (j : J) : yFactor labels j ≫ ds j = yBase := by
  apply hom_ext B 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro x
  cases x
  rw [Category.assoc, map_coord 2 2 (d j), ← Category.assoc]
  change (d j).hom ((yFactor labels j ≫ coord S 2 2 i) PUnit.unit) = _
  rw [yFactor, pointCoord, pointCoord]
  rfl

private def xWide : T ⟶ (old J).pt := WidePullbackCone.IsLimit.lift (original J)
  xBase (xFactor labels) (oldOver labels)
private def yWide : T ⟶ (changed J).pt := WidePullbackCone.IsLimit.lift (shifted J)
  yBase (yFactor labels) (newOver labels)

private theorem agree : xWide labels ≫ (old J).base = yBase ≫ map 2 2 g := by
  rw [xWide, WidePullbackCone.IsLimit.lift_base]
  apply hom_ext A 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro x
  cases x
  rw [Category.assoc, map_coord 2 2 g, ← Category.assoc]
  change _ = baseRed ((yBase ≫ coord B 2 2 i) PUnit.unit)
  rw [pointCoord, pointCoord]
  exact (baseReduction i).symm

private def xPullback := pullback.lift (xWide labels) yBase (agree labels)

private theorem forwardOld (j : J) :
    yWide labels ≫ (comparison J).hom ≫ pullback.fst (old J).base (map 2 2 g) ≫ (old J).π j =
      yFactor labels j ≫ map 2 2 (a j) := by
  have hfst : (comparison J).hom ≫ pullback.fst (old J).base (map 2 2 g) =
      toOriginal 2 2 f g a d square (old J) (original J) (changed J) :=
    (limit.isLimit _).fac (pastedCone 2 2 f g a d square (old J) (original J) (changed J))
      WalkingCospan.left
  rw [← Category.assoc (comparison J).hom, hfst, toOriginal, WidePullbackCone.IsLimit.lift_π,
    ← Category.assoc, yWide, WidePullbackCone.IsLimit.lift_π]

private theorem forwardNew :
    yWide labels ≫ (comparison J).hom ≫ pullback.snd (old J).base (map 2 2 g) = yBase := by
  have hsnd : (comparison J).hom ≫ pullback.snd (old J).base (map 2 2 g) = (changed J).base :=
    (limit.isLimit _).fac (pastedCone 2 2 f g a d square (old J) (original J) (changed J))
      WalkingCospan.right
  rw [hsnd, yWide, WidePullbackCone.IsLimit.lift_base]

private theorem inverseFactor (j : J) :
    xPullback labels ≫ (comparison J).inv ≫ (changed J).π j ≫ map 2 2 (a j) =
      xFactor labels j := by
  let p : PullbackCone (old J).base (map 2 2 g) := limit.cone _
  let leg (i : J) := PullbackCone.IsLimit.lift
    (binaryTupleLimit 2 2 (f i) g (a i) (d i) (square i) (binLimit i))
    (p.fst ≫ (old J).π i) p.snd (by rw [Category.assoc, (old J).condition, p.condition])
  have hc (i : J) : leg i ≫ ds i = p.snd := PullbackCone.IsLimit.lift_snd _ _ _ _
  have hread :
      (pastedLimit 2 2 f g a d square binLimit (old J) (original J)
        (changed J) (shifted J)).lift p ≫
        (changed J).π j ≫ map 2 2 (a j) = p.fst ≫ (old J).π j := by
    change WidePullbackCone.IsLimit.lift (shifted J) p.snd leg hc ≫
      (changed J).π j ≫ map 2 2 (a j) = _
    rw [← Category.assoc, WidePullbackCone.IsLimit.lift_π]
    exact PullbackCone.IsLimit.lift_fst _ _ _ _
  change xPullback labels ≫
    (pastedLimit 2 2 f g a d square binLimit (old J) (original J) (changed J) (shifted J)).lift p ≫
      (changed J).π j ≫ map 2 2 (a j) = _
  rw [hread]
  change xPullback labels ≫ pullback.fst (old J).base (map 2 2 g) ≫ (old J).π j = _
  rw [← Category.assoc, xPullback, pullback.lift_fst, xWide, WidePullbackCone.IsLimit.lift_π]

end Points

private def mixed (z : T ⟶ D R) : R :=
  (z ≫ coord R 2 2 0) PUnit.unit * (z ≫ coord R 2 2 1) PUnit.unit

example : ¬ Function.Injective g.hom := fun hc ↦
  (by decide : (16 : B) ≠ 0) (hc (by decide : g.hom 16 = g.hom 0))

private theorem nativeRead (j : Bool) (i : Fin 2) :
    ((yFactor id j ≫ map 2 2 (a j)) ≫ coord R 2 2 i) PUnit.unit = factor j i := by
  rw [Category.assoc, map_coord 2 2 (a j), ← Category.assoc]
  change (a j).hom ((yFactor id j ≫ coord S 2 2 i) PUnit.unit) = _
  rw [yFactor, pointCoord]
  rfl

example : mixed (yWide id ≫ (comparison Bool).hom ≫
      pullback.fst (old Bool).base (map 2 2 g) ≫ (old Bool).π false) = 128 ∧
    mixed (yWide id ≫ (comparison Bool).hom ≫
      pullback.fst (old Bool).base (map 2 2 g) ≫ (old Bool).π true) = 256 := by
  rw [forwardOld id false, forwardOld id true]
  simp only [mixed]
  rw [nativeRead false 0, nativeRead false 1, nativeRead true 0, nativeRead true 1]
  decide

example : mixed (xPullback id ≫ (comparison Bool).inv ≫
      (changed Bool).π false ≫ map 2 2 (a false)) = 128 ∧
    mixed (xPullback id ≫ (comparison Bool).inv ≫
      (changed Bool).π true ≫ map 2 2 (a true)) = 256 := by
  rw [inverseFactor id false, inverseFactor id true]
  simp only [mixed, xFactor, pointCoord]
  decide

private abbrev emptyLabels : Fin 0 → Bool := isEmptyElim

example (i : Fin 2) :
    ((yWide emptyLabels ≫ (comparison (Fin 0)).hom ≫
      pullback.fst (old (Fin 0)).base (map 2 2 g) ≫ (old (Fin 0)).base) ≫
      coord A 2 2 i) PUnit.unit = oldBase i := by
  have hbase : yWide emptyLabels ≫ (comparison (Fin 0)).hom ≫
      pullback.fst (old (Fin 0)).base (map 2 2 g) ≫ (old (Fin 0)).base =
      yBase ≫ map 2 2 g := by
    rw [pullback.condition, ← Category.assoc (comparison (Fin 0)).hom,
      ← Category.assoc (yWide emptyLabels), forwardNew emptyLabels]
  rw [hbase, Category.assoc, map_coord 2 2 g, ← Category.assoc]
  change baseRed ((yBase ≫ coord B 2 2 i) PUnit.unit) = _
  rw [pointCoord]
  exact baseReduction i

end HigherTupleWidePullbackBaseChangeTests
