/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChangeComp
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChange
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackBaseChange
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Data.ZMod.Basic

/-!
The stages `ZMod 256 → ZMod 64 → ZMod 16` both forget nonzero information. The two
original `ZMod 512` factors contribute cubic-zero tuples with mixed products `128` and `256`.
The iterated and direct factor carriers are their nested and single native pullbacks,
respectively. In the empty diagram the final tuple still reads `(88, 80)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackIteratedBaseChangeTests

open HigherTupleWidePullbackBaseChangeTests (internal point pointCoord)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev B₀ := ZMod 16
private abbrev B₁ := ZMod 64
private abbrev B₂ := ZMod 256
private abbrev R := ZMod 512
private abbrev T := 𝟙_ Type
private abbrev D (X : Type) [CommRing X] := higherInfinitesimalsTuple X 2 2
private abbrev cubeZero {X : Type} [CommRing X] (xs : Fin 2 → X) : Prop :=
  ∀ i j k, xs i * xs j * xs k = 0

private abbrev fr : R →+* B₀ := ZMod.castHom (by decide : 16 ∣ 512) B₀
private abbrev g₁ : B₁ →+* B₀ := ZMod.castHom (by decide : 16 ∣ 64) B₀
private abbrev g₂ : B₂ →+* B₁ := ZMod.castHom (by decide : 64 ∣ 256) B₁
private abbrev g₃ : B₂ →+* B₀ := g₁.comp g₂

private abbrev carrier {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (f : X →+* Z) (g : Y →+* Z) :=
  CommRingCat.pullbackCone (CommRingCat.ofHom f) (CommRingCat.ofHom g)

private abbrev L {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (f : X →+* Z) (g : Y →+* Z) := (carrier f g).fst.hom
private abbrev P {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (f : X →+* Z) (g : Y →+* Z) := (carrier f g).snd.hom

private theorem binSquare {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (f : X →+* Z) (g : Y →+* Z) :
    (internal (L f g)).hom ≫ (internal f).hom =
      (internal (P f g)).hom ≫ (internal g).hom :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property

private def binLimit {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (f : X →+* Z) (g : Y →+* Z) :
    IsLimit (PullbackCone.mk (internal (L f g)).hom (internal (P f g)).hom (binSquare f g)) :=
  (Types.pullbackLimitCone (internal f).hom (internal g).hom).isLimit

private abbrev f₀ := fr
private abbrev f₁ := P fr g₁
private abbrev f₂ := P f₁ g₂
private abbrev f₃ := P fr g₃
private abbrev a₁ := L fr g₁
private abbrev a₂ := L f₁ g₂
private abbrev a₃ := L fr g₃

private abbrev ringLeg {J X Y : Type} [CommRing X] [CommRing Y] (f : X →+* Y) (_ : J) :=
  internal f

private abbrev cone {X Y : Type} [CommRing X] [CommRing Y] (J : Type) (f : X →+* Y) :
    WidePullbackCone (fun _ : J ↦ map 2 2 (internal f)) :=
  limit.cone (WidePullbackShape.wideCospan (D Y) (fun _ : J ↦ D X)
    (fun _ : J ↦ map 2 2 (internal f)))

private abbrev lim {X Y : Type} [CommRing X] [CommRing Y] (J : Type) (f : X →+* Y) :
    IsLimit (cone J f) := limit.isLimit _

private abbrev comparison (J : Type) :=
  widePullbackTupleIteratedBaseChangeIso 2 2 (g₁ := internal g₁) (g₂ := internal g₂)
    (ringLeg a₁) (ringLeg a₂) (ringLeg a₃)
    (fun _ : J ↦ binSquare fr g₁) (fun _ : J ↦ binSquare f₁ g₂)
    (fun _ : J ↦ binSquare fr g₃)
    (fun _ : J ↦ binLimit fr g₁) (fun _ : J ↦ binLimit f₁ g₂)
    (fun _ : J ↦ binLimit fr g₃)
    (cone J f₀) (lim J f₀) (cone J f₁) (lim J f₁) (cone J f₂) (lim J f₂)
    (cone J f₃) (lim J f₃)

private def base₂ : Fin 2 → B₂ := ![88, 80]
private abbrev base₁ (i : Fin 2) : B₁ := g₂ (base₂ i)
private def factor (j : Bool) : Fin 2 → R := if j then ![24, 32] else ![8, 16]
private theorem baseCubic : cubeZero base₂ := by decide
private theorem factorCubic (j : Bool) : cubeZero (factor j) := by cases j <;> decide
private theorem agree₀ (j : Bool) (i : Fin 2) : fr (factor j i) = g₃ (base₂ i) := by
  revert i
  cases j <;> decide

private def midValue (j : Bool) (i : Fin 2) : (carrier fr g₁).pt :=
  ⟨(factor j i, base₁ i), agree₀ j i⟩
private def itValue (j : Bool) (i : Fin 2) : (carrier f₁ g₂).pt :=
  ⟨(midValue j i, base₂ i), rfl⟩
private def dirValue (j : Bool) (i : Fin 2) : (carrier fr g₃).pt :=
  ⟨(factor j i, base₂ i), agree₀ j i⟩

private theorem midCubic (j : Bool) : cubeZero (midValue j) := by
  intro i l m
  apply Subtype.ext (Prod.ext (factorCubic j i l m) ?_)
  change g₂ (base₂ i) * g₂ (base₂ l) * g₂ (base₂ m) = 0
  rw [← map_mul, ← map_mul, baseCubic, map_zero]

private theorem itCubic (j : Bool) : cubeZero (itValue j) := fun i l m ↦
  Subtype.ext (Prod.ext (midCubic j i l m) (baseCubic i l m))
private theorem dirCubic (j : Bool) : cubeZero (dirValue j) := fun i l m ↦
  Subtype.ext (Prod.ext (factorCubic j i l m) (baseCubic i l m))

private theorem mapPoint {X Y : Type} [CommRing X] [CommRing Y] (f : X →+* Y)
    (xs : Fin 2 → X) (hx : cubeZero xs) (ys : Fin 2 → Y) (hy : cubeZero ys)
    (he : ∀ i, f (xs i) = ys i) : point xs hx ≫ map 2 2 (internal f) = point ys hy := by
  apply hom_ext Y 2 2
  intro i
  apply ConcreteCategory.hom_ext
  intro x
  cases x
  rw [Category.assoc, map_coord 2 2 (internal f), ← Category.assoc]
  change f ((point xs hx ≫ coord X 2 2 i) PUnit.unit) = _
  rw [pointCoord, pointCoord, he]

private abbrev finalPoint := point base₂ baseCubic

private def iteratedPoint {J : Type} (labels : J → Bool) : T ⟶ (cone J f₂).pt :=
  WidePullbackCone.IsLimit.lift (lim J f₂) finalPoint
    (fun j ↦ point (itValue (labels j)) (itCubic (labels j))) (fun j ↦
      mapPoint f₂ (itValue (labels j)) (itCubic (labels j)) base₂ baseCubic (fun _ ↦ rfl))

private def directPoint {J : Type} (labels : J → Bool) : T ⟶ (cone J f₃).pt :=
  WidePullbackCone.IsLimit.lift (lim J f₃) finalPoint
    (fun j ↦ point (dirValue (labels j)) (dirCubic (labels j))) (fun j ↦
      mapPoint f₃ (dirValue (labels j)) (dirCubic (labels j)) base₂ baseCubic (fun _ ↦ rfl))

private abbrev mt (J : Type) := toOriginal 2 2 (ringLeg f₀) (internal g₁) (ringLeg a₁)
  (ringLeg f₁) (fun _ : J ↦ binSquare fr g₁) (cone J f₀) (lim J f₀) (cone J f₁)
private abbrev ms (J : Type) := toOriginal 2 2 (ringLeg f₁) (internal g₂) (ringLeg a₂)
  (ringLeg f₂) (fun _ : J ↦ binSquare f₁ g₂) (cone J f₁) (lim J f₁) (cone J f₂)
private abbrev md (J : Type) := toOriginal 2 2 (ringLeg f₀) (internal g₂ ≫ internal g₁)
  (ringLeg a₃) (ringLeg f₃) (fun _ : J ↦ binSquare fr g₃) (cone J f₀) (lim J f₀) (cone J f₃)

private theorem mtProj {J : Type} (j : J) : mt J ≫ (cone J f₀).π j =
    (cone J f₁).π j ≫ map 2 2 (internal a₁) := WidePullbackCone.IsLimit.lift_π (lim J f₀) _ _ _ j
private theorem msProj {J : Type} (j : J) : ms J ≫ (cone J f₁).π j =
    (cone J f₂).π j ≫ map 2 2 (internal a₂) := WidePullbackCone.IsLimit.lift_π (lim J f₁) _ _ _ j
private theorem mdProj {J : Type} (j : J) : md J ≫ (cone J f₀).π j =
    (cone J f₃).π j ≫ map 2 2 (internal a₃) := WidePullbackCone.IsLimit.lift_π (lim J f₀) _ _ _ j

private abbrev iterLimit (J : Type) := (successiveTuplePullback 2 2
  (g₁ := internal g₁) (g₂ := internal g₂) (ringLeg a₁) (ringLeg a₂)
  (fun _ : J ↦ binSquare fr g₁) (fun _ : J ↦ binSquare f₁ g₂)
  (fun _ : J ↦ binLimit fr g₁) (fun _ : J ↦ binLimit f₁ g₂)
  (cone J f₀) (lim J f₀) (cone J f₁) (lim J f₁) (cone J f₂) (lim J f₂)).isLimit

private abbrev directLimit (J : Type) := pastedLimit 2 2 (ringLeg f₀)
  (internal g₂ ≫ internal g₁) (ringLeg a₃) (ringLeg f₃)
  (fun _ : J ↦ binSquare fr g₃) (fun _ : J ↦ binLimit fr g₃)
  (cone J f₀) (lim J f₀) (cone J f₃) (lim J f₃)

private theorem readForward (J : Type) : (comparison J).val.hom ≫ md J = ms J ≫ mt J :=
  IsLimit.conePointUniqueUpToIso_hom_comp (iterLimit J) (directLimit J) WalkingCospan.left
private theorem readInverse (J : Type) : (comparison J).val.inv ≫ (ms J ≫ mt J) = md J :=
  IsLimit.conePointUniqueUpToIso_inv_comp (iterLimit J) (directLimit J) WalkingCospan.left

private def oldPoint (j : Bool) : T ⟶ D R := point (factor j) (factorCubic j)

private theorem successiveProj {J : Type} (j : J) : (ms J ≫ mt J) ≫ (cone J f₀).π j =
    (cone J f₂).π j ≫ map 2 2 (internal a₂) ≫ map 2 2 (internal a₁) := by
  rw [Category.assoc, mtProj, ← Category.assoc (ms J), msProj, Category.assoc]

private theorem readNested {J : Type} (labels : J → Bool) (j : J) :
    iteratedPoint labels ≫ ms J ≫ mt J ≫ (cone J f₀).π j = oldPoint (labels j) := by
  rw [← Category.assoc (ms J), successiveProj, ← Category.assoc (iteratedPoint labels),
    iteratedPoint, WidePullbackCone.IsLimit.lift_π, ← Category.assoc]
  rw [mapPoint a₂ _ _ _ (midCubic (labels j)) (fun _ ↦ rfl)]
  exact mapPoint a₁ _ _ _ _ (fun _ ↦ rfl)

private theorem readDirect {J : Type} (labels : J → Bool) (j : J) :
    directPoint labels ≫ md J ≫ (cone J f₀).π j = oldPoint (labels j) := by
  rw [mdProj, ← Category.assoc, directPoint, WidePullbackCone.IsLimit.lift_π]
  exact mapPoint a₃ _ _ _ _ (fun _ ↦ rfl)

private def mixed (z : T ⟶ D R) : R :=
  (z ≫ coord R 2 2 0) PUnit.unit * (z ≫ coord R 2 2 1) PUnit.unit

private theorem mixedRead : mixed (oldPoint false) = 128 ∧ mixed (oldPoint true) = 256 := by
  simp only [mixed, oldPoint, pointCoord]
  decide

example : mixed (iteratedPoint id ≫ (comparison Bool).val.hom ≫
      (cone Bool f₃).π false ≫ map 2 2 (internal a₃)) = 128 ∧
    mixed (iteratedPoint id ≫ (comparison Bool).val.hom ≫
      (cone Bool f₃).π true ≫ map 2 2 (internal a₃)) = 256 := by
  have h (j : Bool) : iteratedPoint id ≫ (comparison Bool).val.hom ≫
      (cone Bool f₃).π j ≫ map 2 2 (internal a₃) = oldPoint j := by
    rw [← mdProj, ← Category.assoc (comparison Bool).val.hom, readForward, Category.assoc]
    exact readNested id j
  rw [h false, h true]
  exact mixedRead

example : mixed (directPoint Bool.not ≫ (comparison Bool).val.inv ≫
      (cone Bool f₂).π false ≫ map 2 2 (internal a₂) ≫ map 2 2 (internal a₁)) = 256 ∧
    mixed (directPoint Bool.not ≫ (comparison Bool).val.inv ≫
      (cone Bool f₂).π true ≫ map 2 2 (internal a₂) ≫ map 2 2 (internal a₁)) = 128 := by
  have h (j : Bool) : directPoint Bool.not ≫ (comparison Bool).val.inv ≫
      (cone Bool f₂).π j ≫ map 2 2 (internal a₂) ≫ map 2 2 (internal a₁) =
        oldPoint (Bool.not j) := by
    rw [← successiveProj, ← Category.assoc (comparison Bool).val.inv, readInverse]
    exact readDirect Bool.not j
  rw [h false, h true]
  exact ⟨mixedRead.2, mixedRead.1⟩

example : ¬ Function.Injective (internal g₁).hom := fun h ↦
  (by decide : (16 : B₁) ≠ 0) (h (by decide : g₁ 16 = g₁ 0))
example : ¬ Function.Injective (internal g₂).hom := fun h ↦
  (by decide : (64 : B₂) ≠ 0) (h (by decide : g₂ 64 = g₂ 0))

private abbrev noFactors : Fin 0 → Bool := isEmptyElim

example (i : Fin 2) :
    (iteratedPoint noFactors ≫ (comparison (Fin 0)).val.hom ≫
      (cone (Fin 0) f₃).base ≫ coord B₂ 2 2 i) PUnit.unit = base₂ i ∧
    (directPoint noFactors ≫ (comparison (Fin 0)).val.inv ≫
      (cone (Fin 0) f₂).base ≫ coord B₂ 2 2 i) PUnit.unit = base₂ i := by
  have hf : (comparison (Fin 0)).val.hom ≫ (cone (Fin 0) f₃).base =
      (cone (Fin 0) f₂).base := IsLimit.conePointUniqueUpToIso_hom_comp
        (iterLimit (Fin 0)) (directLimit (Fin 0)) WalkingCospan.right
  have hi : (comparison (Fin 0)).val.inv ≫ (cone (Fin 0) f₂).base =
      (cone (Fin 0) f₃).base := IsLimit.conePointUniqueUpToIso_inv_comp
        (iterLimit (Fin 0)) (directLimit (Fin 0)) WalkingCospan.right
  constructor
  · rw [← Category.assoc (comparison (Fin 0)).val.hom, hf, ← Category.assoc,
      iteratedPoint, WidePullbackCone.IsLimit.lift_base, pointCoord]
  · rw [← Category.assoc (comparison (Fin 0)).val.inv, hi, ← Category.assoc,
      directPoint, WidePullbackCone.IsLimit.lift_base, pointCoord]

end HigherTupleWidePullbackIteratedBaseChangeTests
