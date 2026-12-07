/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideBaseChangeFactorMap
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChange
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Basic

/-!
The old factors change by reduction from modulus `1536` to modulus `512`, over the
fixed base `ZMod 16`. The new base is `ZMod 64`. The two factor tuples reduce to
`(8,16)` and `(24,32)`, which have distinct surviving mixed products.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWideBaseChangeFactorMapTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev B := ZMod 64
private abbrev U := 𝟙_ Type
private abbrev D (X : Type) [CommRing X] := higherInfinitesimalsTuple X 2 2
private abbrev reduceA (r : ℕ) (hr : 16 ∣ r) : ZMod r →+* A := ZMod.castHom hr A
private abbrev reduceB : B →+* A := ZMod.castHom (by decide : 16 ∣ 64) A
private abbrev reduceFactor : ZMod 1536 →+* ZMod 512 := ZMod.castHom (by decide) _

private def internal {X Y : Type} [CommRing X] [CommRing Y] (r : X →+* Y) :
    CommRingObjCat.mk X ⟶ CommRingObjCat.mk Y where
  hom := ↾fun x ↦ r x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_mul ab.1 ab.2) }

private abbrev carrier (r : ℕ) (hr : 16 ∣ r) :=
  CommRingCat.pullbackCone (CommRingCat.ofHom (reduceA r hr)) (CommRingCat.ofHom reduceB)
private abbrev S (r : ℕ) (hr : 16 ∣ r) : Type := (carrier r hr).pt
private abbrev f (r : ℕ) (hr : 16 ∣ r) {J : Type} (_ : J) := internal (reduceA r hr)
private abbrev g := internal reduceB
private abbrev a (r : ℕ) (hr : 16 ∣ r) {J : Type} (_ : J) := internal (carrier r hr).fst.hom
private abbrev d (r : ℕ) (hr : 16 ∣ r) {J : Type} (_ : J) := internal (carrier r hr).snd.hom
private theorem square (r : ℕ) (hr : 16 ∣ r) {J : Type} (j : J) :
    (a r hr j).hom ≫ (f r hr j).hom = (d r hr j).hom ≫ g.hom :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property
private def binLimit (r : ℕ) (hr : 16 ∣ r) {J : Type} (j : J) :
    IsLimit (PullbackCone.mk (a r hr j).hom (d r hr j).hom (square r hr j)) :=
  (Types.pullbackLimitCone (f r hr j).hom g.hom).isLimit

private abbrev oldDiagram (r : ℕ) (hr : 16 ∣ r) (J : Type) :=
  WidePullbackShape.wideCospan (D A) (fun _ : J ↦ D (ZMod r)) (fun j ↦ map 2 2 (f r hr j))
private abbrev newDiagram (r : ℕ) (hr : 16 ∣ r) (J : Type) :=
  WidePullbackShape.wideCospan (D B) (fun _ : J ↦ D (S r hr)) (fun j ↦ map 2 2 (d r hr j))
private abbrev old (r : ℕ) (hr : 16 ∣ r) (J : Type) :
    WidePullbackCone (fun j : J ↦ map 2 2 (f r hr j)) := limit.cone (oldDiagram r hr J)
private abbrev shifted (r : ℕ) (hr : 16 ∣ r) (J : Type) :
    WidePullbackCone (fun j : J ↦ map 2 2 (d r hr j)) := limit.cone (newDiagram r hr J)
private abbrev oldLimit (r : ℕ) (hr : 16 ∣ r) (J : Type) := limit.isLimit (oldDiagram r hr J)
private abbrev newLimit (r : ℕ) (hr : 16 ∣ r) (J : Type) := limit.isLimit (newDiagram r hr J)

private abbrev hi : 16 ∣ 1536 := by decide
private abbrev lo : 16 ∣ 512 := by decide
private abbrev p {J : Type} (_ : J) := internal reduceFactor
private theorem overOld {J : Type} (j : J) : p j ≫ f 512 lo j = f 1536 hi j := by
  apply CommRingObjCat.hom_ext
  apply ConcreteCategory.hom_ext
  intro (x : ZMod 1536)
  change reduceA 512 lo (reduceFactor x) = reduceA 1536 hi x
  exact DFunLike.congr_fun (ZMod.castHom_comp lo (by decide : 512 ∣ 1536)) x

private abbrev start (J : Type) := old 1536 hi J
private abbrev finish (J : Type) := old 512 lo J
private abbrev before (J : Type) := shifted 1536 hi J
private abbrev after (J : Type) := shifted 512 lo J

private abbrev oldMap (J : Type) : (start J).pt ⟶ (finish J).pt :=
  wideTupleMapOverBase 2 2 (start J) (finish J) (oldLimit 512 lo J) (fun j ↦ map 2 2 (p j))
    (fun j ↦ (map_comp 2 2 (p j) (f 512 lo j)).symm.trans (congrArg (map 2 2) (overOld j)))
private abbrev q {J : Type} (j : J) := baseChangedTupleFactorMap 2 2 (f 512 lo j) g
  (a 1536 hi j) (d 1536 hi j) (a 512 lo j) (d 512 lo j)
  (square 1536 hi j) (square 512 lo j) (binLimit 512 lo j) (p j) (overOld j)
private theorem nativeOldBase (J : Type) : oldMap J ≫ (finish J).base = (start J).base := by
  unfold oldMap wideTupleMapOverBase
  exact WidePullbackCone.IsLimit.lift_base (oldLimit 512 lo J) _ _ _

private theorem nativeOldFactor {J : Type} (j : J) :
    oldMap J ≫ (finish J).π j = (start J).π j ≫ map 2 2 (p j) := by
  unfold oldMap wideTupleMapOverBase
  exact WidePullbackCone.IsLimit.lift_π (oldLimit 512 lo J) _ _ _ j

private theorem nativeChangedFst {J : Type} (j : J) :
    q j ≫ map 2 2 (a 512 lo j) = map 2 2 (a 1536 hi j) ≫ map 2 2 (p j) := by
  unfold q baseChangedTupleFactorMap
  exact PullbackCone.IsLimit.lift_fst
    (binaryTupleLimit 2 2 (f 512 lo j) g (a 512 lo j) (d 512 lo j)
      (square 512 lo j) (binLimit 512 lo j)) _ _ _

private theorem nativeChangedSnd {J : Type} (j : J) :
    q j ≫ map 2 2 (d 512 lo j) = map 2 2 (d 1536 hi j) := by
  unfold q baseChangedTupleFactorMap
  exact PullbackCone.IsLimit.lift_snd
    (binaryTupleLimit 2 2 (f 512 lo j) g (a 512 lo j) (d 512 lo j)
      (square 512 lo j) (binLimit 512 lo j)) _ _ _

private abbrev newMap (J : Type) : (before J).pt ⟶ (after J).pt :=
  wideTupleMapOverBase 2 2 (before J) (after J) (newLimit 512 lo J) q nativeChangedSnd

private theorem nativeNewBase (J : Type) : newMap J ≫ (after J).base = (before J).base := by
  unfold newMap wideTupleMapOverBase
  exact WidePullbackCone.IsLimit.lift_base (newLimit 512 lo J) _ _ _

private theorem nativeNewFactor {J : Type} (j : J) :
    newMap J ≫ (after J).π j = (before J).π j ≫ q j := by
  unfold newMap wideTupleMapOverBase
  exact WidePullbackCone.IsLimit.lift_π (newLimit 512 lo J) _ _ _ j
private abbrev cmp (r : ℕ) (hr : 16 ∣ r) (J : Type) :
    (shifted r hr J).pt ≅ pullback (old r hr J).base (map 2 2 g) :=
  widePullbackTupleBaseChangeIso 2 2 (f r hr) g (a r hr) (d r hr) (square r hr)
    (binLimit r hr) (old r hr J) (oldLimit r hr J) (shifted r hr J) (newLimit r hr J)
private abbrev pbMap (J : Type) :=
  pullback.map (start J).base (map 2 2 g) (finish J).base (map 2 2 g)
    (oldMap J) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, nativeOldBase]) (by simp)

private def point {X : Type} [CommRing X] (x : Fin 2 → X)
    (hx : ∀ i j k, x i * x j * x k = 0) : U ⟶ D X :=
  lift X 2 2 (fun i ↦ ↾fun _ ↦ x i) (fun word ↦ by
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.ext_apply fun _ ↦ hx (word 0) (word 1) (word 2))

private theorem point_read {X : Type} [CommRing X] (x : Fin 2 → X)
    (hx : ∀ i j k, x i * x j * x k = 0) (i : Fin 2) :
    (point x hx ≫ coord X 2 2 i) PUnit.unit = x i :=
  ConcreteCategory.congr_hom (lift_coord X 2 2 _ _ i) PUnit.unit

private def sourceValues (j : Bool) : Fin 2 → ZMod 1536 :=
  if j then ![24, 1056] else ![1032, 528]
private def baseValues : Fin 2 → B := ![24, 16]
private theorem source_words : ∀ j i l m,
    sourceValues j i * sourceValues j l * sourceValues j m = 0 := by decide
private theorem base_words : ∀ i l m, baseValues i * baseValues l * baseValues m = 0 := by decide
private theorem agrees : ∀ j i,
    reduceA 1536 hi (sourceValues j i) = reduceB (baseValues i) := by decide

section Readback

variable {J : Type} (labels : J → Bool)

private def paired (j : J) (i : Fin 2) : S 1536 hi :=
  ⟨(sourceValues (labels j) i, baseValues i), agrees (labels j) i⟩
private theorem paired_words (j : J) (i l m : Fin 2) :
    paired labels j i * paired labels j l * paired labels j m = 0 :=
  Subtype.ext (Prod.ext (source_words (labels j) i l m) (base_words i l m))
private def inputFactor (j : J) := point (paired labels j) (paired_words labels j)
private abbrev inputBase := point baseValues base_words

private theorem overNew (j : J) : inputFactor labels j ≫ map 2 2 (d 1536 hi j) = inputBase := by
  apply hom_ext B 2 2
  intro i
  apply ConcreteCategory.ext_apply
  rintro ⟨⟩
  rw [Category.assoc, map_coord 2 2 (d 1536 hi j), ← Category.assoc]
  change (d 1536 hi j).hom ((inputFactor labels j ≫ coord (S 1536 hi) 2 2 i) PUnit.unit) = _
  rw [inputFactor, point_read, point_read]
  rfl

private def input : U ⟶ (before J).pt := WidePullbackCone.IsLimit.lift (newLimit 1536 hi J)
  inputBase (inputFactor labels) (overNew labels)

private theorem cmpFactor (r : ℕ) (hr : 16 ∣ r) (j : J) :
    (cmp r hr J).hom ≫ pullback.fst (old r hr J).base (map 2 2 g) ≫ (old r hr J).π j =
      (shifted r hr J).π j ≫ map 2 2 (a r hr j) := by
  have h := widePullbackTupleBaseChangeIso_inv_π 2 2 (f r hr) g (a r hr) (d r hr)
    (square r hr) (binLimit r hr) (old r hr J) (oldLimit r hr J)
    (shifted r hr J) (newLimit r hr J) j
  change (cmp r hr J).inv ≫ (shifted r hr J).π j ≫ map 2 2 (a r hr j) = _ at h
  rw [← h, ← Category.assoc, (cmp r hr J).hom_inv_id, Category.id_comp]

private abbrev mapFirst := input labels ≫ newMap J ≫ (cmp 512 lo J).hom
private abbrev compareFirst := input labels ≫ (cmp 1536 hi J).hom ≫ pbMap J
private abbrev targetFst := pullback.fst (finish J).base (map 2 2 g)

private theorem mapped_leg (j : J) :
    mapFirst labels ≫ targetFst ≫ (finish J).π j =
      inputFactor labels j ≫ map 2 2 (a 1536 hi j) ≫ map 2 2 (p j) := by
  change input labels ≫ newMap J ≫ (cmp 512 lo J).hom ≫
    pullback.fst (old 512 lo J).base (map 2 2 g) ≫ (old 512 lo J).π j = _
  rw [cmpFactor 512 lo j, reassoc_of% (nativeNewFactor j), nativeChangedFst]
  rw [← Category.assoc (input labels) ((before J).π j), input, WidePullbackCone.IsLimit.lift_π]

private theorem compared_leg (j : J) :
    compareFirst labels ≫ targetFst ≫ (finish J).π j =
      inputFactor labels j ≫ map 2 2 (a 1536 hi j) ≫ map 2 2 (p j) := by
  simp only [compareFirst, Category.assoc, pullback.lift_fst_assoc]
  rw [nativeOldFactor j, reassoc_of% (cmpFactor 1536 hi j)]
  rw [← Category.assoc (input labels) ((before J).π j), input, WidePullbackCone.IsLimit.lift_π]

private theorem residue_read (j : J) (i : Fin 2) :
    ((inputFactor labels j ≫ map 2 2 (a 1536 hi j) ≫ map 2 2 (p j)) ≫
      coord (ZMod 512) 2 2 i) PUnit.unit = reduceFactor (sourceValues (labels j) i) := by
  rw [Category.assoc, Category.assoc, map_coord, map_coord_assoc, ← Category.assoc,
    ← Category.assoc]
  change reduceFactor ((a 1536 hi j).hom
    ((inputFactor labels j ≫ coord (S 1536 hi) 2 2 i) PUnit.unit)) = _
  rw [inputFactor, point_read]
  rfl

end Readback

private def mixed (x : U ⟶ D (ZMod 512)) : ZMod 512 :=
  (x ≫ coord (ZMod 512) 2 2 0) PUnit.unit * (x ≫ coord (ZMod 512) 2 2 1) PUnit.unit

example : ¬ Function.Injective (p true).hom ∧ ¬ Function.Injective g.hom :=
  ⟨fun h ↦ (by decide : (512 : ZMod 1536) ≠ 0) (h (by decide)),
    fun h ↦ (by decide : (16 : B) ≠ 0) (h (by decide))⟩

example : mixed (mapFirst id ≫ targetFst ≫ (finish Bool).π false) = 128 ∧
    mixed (mapFirst id ≫ targetFst ≫ (finish Bool).π true) = 256 := by
  rw [mapped_leg id false, mapped_leg id true]
  simp only [mixed]
  rw [residue_read id false 0, residue_read id false 1,
    residue_read id true 0, residue_read id true 1]
  decide

example : mixed (compareFirst id ≫ targetFst ≫ (finish Bool).π false) = 128 ∧
    mixed (compareFirst id ≫ targetFst ≫ (finish Bool).π true) = 256 := by
  rw [compared_leg id false, compared_leg id true]
  simp only [mixed]
  rw [residue_read id false 0, residue_read id false 1,
    residue_read id true 0, residue_read id true 1]
  decide

private abbrev empty : Fin 0 → Bool := isEmptyElim

example (i : Fin 2) : ((mapFirst empty ≫ pullback.snd (finish (Fin 0)).base (map 2 2 g)) ≫
    coord B 2 2 i) PUnit.unit = baseValues i := by
  have h := widePullbackTupleBaseChangeIso_hom_snd 2 2 (f 512 lo) g (a 512 lo) (d 512 lo)
    (square 512 lo) (binLimit 512 lo) (finish (Fin 0)) (oldLimit 512 lo (Fin 0))
    (after (Fin 0)) (newLimit 512 lo (Fin 0))
  simp only [mapFirst, Category.assoc, reassoc_of% h, reassoc_of% (nativeNewBase (Fin 0))]
  rw [← Category.assoc (input empty) ((before (Fin 0)).base), input,
    WidePullbackCone.IsLimit.lift_base]
  exact point_read _ _ _

example (i : Fin 2) : ((compareFirst empty ≫ pullback.snd (finish (Fin 0)).base (map 2 2 g)) ≫
    coord B 2 2 i) PUnit.unit = baseValues i := by
  have h := widePullbackTupleBaseChangeIso_hom_snd 2 2 (f 1536 hi) g (a 1536 hi) (d 1536 hi)
    (square 1536 hi) (binLimit 1536 hi) (start (Fin 0)) (oldLimit 1536 hi (Fin 0))
    (before (Fin 0)) (newLimit 1536 hi (Fin 0))
  simp only [compareFirst, Category.assoc, pullback.lift_snd_assoc, Category.id_comp, reassoc_of% h]
  rw [← Category.assoc (input empty) ((before (Fin 0)).base), input,
    WidePullbackCone.IsLimit.lift_base]
  exact point_read _ _ _

example : newMap Bool ≫ (cmp 512 lo Bool).hom = (cmp 1536 hi Bool).hom ≫ pbMap Bool :=
  widePullbackTupleBaseChangeIso_factor_naturality 2 2 (f 1536 hi) (f 512 lo) g
    (a 1536 hi) (d 1536 hi) (a 512 lo) (d 512 lo) (square 1536 hi) (square 512 lo)
    (binLimit 1536 hi) (binLimit 512 lo) p overOld (start Bool) (oldLimit 1536 hi Bool)
    (finish Bool) (oldLimit 512 lo Bool) (before Bool) (newLimit 1536 hi Bool)
    (after Bool) (newLimit 512 lo Bool)

end HigherTupleWideBaseChangeFactorMapTests
