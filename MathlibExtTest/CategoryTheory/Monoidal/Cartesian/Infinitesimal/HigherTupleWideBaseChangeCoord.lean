/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideBaseChangeCoord
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Basic

/-!
Over the reduction from `ZMod 64` to `ZMod 16`, select the coordinates `1,0,1` of
cubic-zero pairs. The two factors of modulus `512` have distinct surviving mixed
products; the chosen base tuple stays nonzero even when there are no factors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWideBaseChangeCoordTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev B := ZMod 64
private abbrev R := ZMod 512
private abbrev U := 𝟙_ Type
private abbrev D (X : Type) [CommRing X] (n : ℕ) := higherInfinitesimalsTuple X 2 n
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

private abbrev fs (n : ℕ) {J : Type} (j : J) := map 2 n (f j)
private abbrev ds (n : ℕ) {J : Type} (j : J) := map 2 n (d j)
private abbrev old (n : ℕ) (J : Type) : WidePullbackCone (fs n (J := J)) :=
  limit.cone (WidePullbackShape.wideCospan (D A n) (fun _ : J ↦ D R n) (fs n))
private abbrev changed (n : ℕ) (J : Type) : WidePullbackCone (ds n (J := J)) :=
  limit.cone (WidePullbackShape.wideCospan (D B n) (fun _ : J ↦ D S n) (ds n))
private abbrev oldLimit (n : ℕ) (J : Type) := limit.isLimit (WidePullbackShape.wideCospan
  (D A n) (fun _ : J ↦ D R n) (fs n))
private abbrev changedLimit (n : ℕ) (J : Type) := limit.isLimit (WidePullbackShape.wideCospan
  (D B n) (fun _ : J ↦ D S n) (ds n))
private abbrev cmp (n : ℕ) (J : Type) :
    (changed n J).pt ≅ pullback (old n J).base (map 2 n g) :=
  widePullbackTupleBaseChangeIso 2 n f g a d square binLimit (old n J) (oldLimit n J)
    (changed n J) (changedLimit n J)

private def selectLabels : Fin 3 → Fin 2 := ![1, 0, 1]
private abbrev onOld (J : Type) := widePullbackTupleCoordMap 2 2 3 f selectLabels
  (old 2 J) (old 3 J) (oldLimit 3 J)
private abbrev onChanged (J : Type) := widePullbackTupleCoordMap 2 2 3 d selectLabels
  (changed 2 J) (changed 3 J) (changedLimit 3 J)
private theorem onOldBase (J : Type) :
    onOld J ≫ (old 3 J).base = (old 2 J).base ≫ select A 2 selectLabels := by
  unfold onOld widePullbackTupleCoordMap
  exact WidePullbackCone.IsLimit.lift_base (oldLimit 3 J) _ _ _

private abbrev onPullback (J : Type) :=
  pullback.map (old 2 J).base (map 2 2 g) (old 3 J).base (map 2 3 g) (onOld J)
    (select B 2 selectLabels) (select A 2 selectLabels)
    (onOldBase J).symm (map_select 2 2 g selectLabels)

private def point {X : Type} [CommRing X] (values : Fin 2 → X)
    (cubic : ∀ i j k, values i * values j * values k = 0) : U ⟶ D X 2 :=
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
private theorem newCubic : ∀ i j k, newBase i * newBase j * newBase k = 0 := by decide
private theorem baseReduction : ∀ i, baseRed (newBase i) = oldBase i := by decide
private def factor (j : Bool) : Fin 2 → R := if j then ![24, 32] else ![8, 16]
private theorem factorCubic : ∀ j i l m, factor j i * factor j l * factor j m = 0 := by decide
private theorem factorReduction : ∀ j i, factRed (factor j i) = oldBase i := by decide

section Points

variable {J : Type} (labels : J → Bool)

private def paired (j : J) (i : Fin 2) : S :=
  ⟨(factor (labels j) i, newBase i),
    (factorReduction (labels j) i).trans (baseReduction i).symm⟩

private theorem pairedCubic (j : J) (i l m : Fin 2) :
    paired labels j i * paired labels j l * paired labels j m = 0 :=
  Subtype.ext (Prod.ext (factorCubic (labels j) i l m) (newCubic i l m))

private def inputFactor (j : J) := point (paired labels j) (pairedCubic labels j)
private abbrev inputBase := point newBase newCubic

private theorem over (j : J) : inputFactor labels j ≫ ds 2 j = inputBase := by
  apply hom_ext B 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro x
  cases x
  rw [Category.assoc, map_coord 2 2 (d j), ← Category.assoc]
  change (d j).hom ((inputFactor labels j ≫ coord S 2 2 i) PUnit.unit) = _
  rw [inputFactor, pointCoord, pointCoord]
  rfl

private def input : U ⟶ (changed 2 J).pt := WidePullbackCone.IsLimit.lift (changedLimit 2 J)
  inputBase (inputFactor labels) (over labels)

private abbrev selectThenCompare := input labels ≫ onChanged J ≫ (cmp 3 J).hom
private abbrev compareThenSelect := input labels ≫ (cmp 2 J).hom ≫ onPullback J

private theorem cmpFactor (n : ℕ) (j : J) :
    (cmp n J).hom ≫ pullback.fst (old n J).base (map 2 n g) ≫ (old n J).π j =
      (changed n J).π j ≫ map 2 n (a j) := by
  have h := widePullbackTupleBaseChangeIso_inv_π 2 n f g a d square binLimit
    (old n J) (oldLimit n J) (changed n J) (changedLimit n J) j
  change (cmp n J).inv ≫ (changed n J).π j ≫ map 2 n (a j) = _ at h
  rw [← h, ← Category.assoc, (cmp n J).hom_inv_id, Category.id_comp]

private theorem changedSelectorProjection (j : J) :
    onChanged J ≫ (changed 3 J).π j = (changed 2 J).π j ≫ select S 2 selectLabels := by
  unfold onChanged widePullbackTupleCoordMap
  exact WidePullbackCone.IsLimit.lift_π (changedLimit 3 J) _ _ _ j

private theorem oldSelectorProjection (j : J) :
    onOld J ≫ (old 3 J).π j = (old 2 J).π j ≫ select R 2 selectLabels := by
  unfold onOld widePullbackTupleCoordMap
  exact WidePullbackCone.IsLimit.lift_π (oldLimit 3 J) _ _ _ j

private theorem readLeft (j : J) (i : Fin 3) :
    ((selectThenCompare labels ≫ pullback.fst (old 3 J).base (map 2 3 g) ≫
      (old 3 J).π j) ≫ coord R 2 3 i) PUnit.unit = factor (labels j) (selectLabels i) := by
  simp only [selectThenCompare, Category.assoc, reassoc_of% (cmpFactor 3 j),
    reassoc_of% (changedSelectorProjection (J := J) j)]
  rw [← Category.assoc (input labels) ((changed 2 J).π j), input, WidePullbackCone.IsLimit.lift_π]
  rw [map_coord 2 3 (a j), select_coord_assoc, ← Category.assoc]
  change (a j).hom ((inputFactor labels j ≫ coord S 2 2 (selectLabels i)) PUnit.unit) = _
  rw [inputFactor, pointCoord]
  rfl

private theorem readRight (j : J) (i : Fin 3) :
    ((compareThenSelect labels ≫ pullback.fst (old 3 J).base (map 2 3 g) ≫
      (old 3 J).π j) ≫ coord R 2 3 i) PUnit.unit = factor (labels j) (selectLabels i) := by
  simp only [compareThenSelect, Category.assoc, pullback.lift_fst_assoc,
    reassoc_of% (oldSelectorProjection (J := J) j), reassoc_of% (cmpFactor 2 j), select_coord]
  rw [← Category.assoc (input labels) ((changed 2 J).π j), input, WidePullbackCone.IsLimit.lift_π]
  rw [map_coord 2 2 (a j), ← Category.assoc]
  change (a j).hom ((inputFactor labels j ≫ coord S 2 2 (selectLabels i)) PUnit.unit) = _
  rw [inputFactor, pointCoord]
  rfl

end Points

private def mixed (z : U ⟶ D R 3) : R :=
  (z ≫ coord R 2 3 0) PUnit.unit * (z ≫ coord R 2 3 1) PUnit.unit

example : ¬ Function.Injective g.hom := fun h ↦
  (by decide : (16 : B) ≠ 0) (h (by decide : g.hom 16 = g.hom 0))

example : mixed (selectThenCompare id ≫ pullback.fst (old 3 Bool).base (map 2 3 g) ≫
      (old 3 Bool).π false) = 128 ∧
    mixed (selectThenCompare id ≫ pullback.fst (old 3 Bool).base (map 2 3 g) ≫
      (old 3 Bool).π true) = 256 := by
  simp only [mixed]
  rw [readLeft id false 0, readLeft id false 1, readLeft id true 0, readLeft id true 1]
  decide

example : mixed (compareThenSelect id ≫ pullback.fst (old 3 Bool).base (map 2 3 g) ≫
      (old 3 Bool).π false) = 128 ∧
    mixed (compareThenSelect id ≫ pullback.fst (old 3 Bool).base (map 2 3 g) ≫
      (old 3 Bool).π true) = 256 := by
  simp only [mixed]
  rw [readRight id false 0, readRight id false 1, readRight id true 0, readRight id true 1]
  decide

example : ((compareThenSelect id ≫ pullback.fst (old 3 Bool).base (map 2 3 g) ≫
    (old 3 Bool).π true) ≫ coord R 2 3 2) PUnit.unit = 32 := by
  rw [readRight]
  decide

private abbrev empty : Fin 0 → Bool := isEmptyElim

private theorem readEmptyBase (i : Fin 3) : ((compareThenSelect empty ≫
    pullback.snd (old 3 (Fin 0)).base (map 2 3 g)) ≫ coord B 2 3 i) PUnit.unit =
      newBase (selectLabels i) := by
  have h := widePullbackTupleBaseChangeIso_hom_snd 2 2 f g a d square binLimit
    (old 2 (Fin 0)) (oldLimit 2 (Fin 0)) (changed 2 (Fin 0)) (changedLimit 2 (Fin 0))
  simp only [compareThenSelect, Category.assoc, pullback.lift_snd_assoc, reassoc_of% h,
    select_coord]
  rw [← Category.assoc (input empty) ((changed 2 (Fin 0)).base), input,
    WidePullbackCone.IsLimit.lift_base]
  exact pointCoord _ _ _

example : (fun i : Fin 3 ↦ ((compareThenSelect empty ≫
    pullback.snd (old 3 (Fin 0)).base (map 2 3 g)) ≫ coord B 2 3 i) PUnit.unit) =
    ![16, 24, 16] := by
  funext i
  rw [readEmptyBase]
  fin_cases i <;> decide

example : onChanged Bool ≫ (cmp 3 Bool).hom = (cmp 2 Bool).hom ≫ onPullback Bool :=
  widePullbackTupleBaseChangeIso_coord_naturality 2 2 3 f selectLabels
    (old 2 Bool) (old 3 Bool) (oldLimit 3 Bool) g a d square binLimit (oldLimit 2 Bool)
    (changed 2 Bool) (changedLimit 2 Bool) (changed 3 Bool) (changedLimit 3 Bool)

end HigherTupleWideBaseChangeCoordTests
