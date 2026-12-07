/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFactorSections
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-! The base is `ZMod 4`. Each target factor has one extra coordinate in `ZMod 36`,
and the source has two. The original wide map takes a different projection at each label. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWidePullbackFactorSectionsTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev Base := ZMod 4
private abbrev F := ZMod 36
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A
private abbrev Total (A : Type) := Base × (Bool → A)
private abbrev Leg (A : Type) := Base × A

private def internal {A A' : Type} [Ring A] [Ring A'] (g : A →+* A') :
    RingObjCat.mk A ⟶ RingObjCat.mk A' where
  hom := ↾fun x ↦ g x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ g.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ g.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ g.map_add x.1 x.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ g.map_mul x.1 x.2) }

section Model

variable (A : Type) [Ring A]

private def project (i : Bool) : Total A →+* Leg A :=
  (RingHom.fst Base (Bool → A)).prod
    ((Pi.evalRingHom (fun _ : Bool ↦ A) i).comp (RingHom.snd Base (Bool → A)))
private abbrev a (_ : Bool) := internal (RingHom.fst Base A)
private abbrev b := internal (RingHom.fst Base (Bool → A))
private abbrev p (i : Bool) := internal (project A i)
private theorem condition (i : Bool) : (p A i).hom ≫ (a A i).hom = (b A).hom := rfl

private def carrierLimit : IsLimit
    (WidePullbackCone.mk (b A).hom (fun i ↦ (p A i).hom) (condition A)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ (s.base x, fun i ↦ (s.π i x).2))
    ?_ ?_ ?_
  · intro s
    rfl
  · intro s i
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun a : s.pt ⟶ Base ↦ a x) (s.condition i)).symm rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun a : s.pt ⟶ Base ↦ a x) hb)
      (funext fun i ↦ congrArg (fun a : s.pt ⟶ Leg A ↦ (a x).2) (hp i))

end Model

section CospanMap

variable {A A' : Type} [Ring A] [Ring A'] (tail : Bool → A →+* A')

private def changeTotal : Total A →+* Total A' where
  toFun x := (x.1, fun i ↦ tail i (x.2 i))
  map_zero' := Prod.ext rfl (funext fun i ↦ (tail i).map_zero)
  map_one' := Prod.ext rfl (funext fun i ↦ (tail i).map_one)
  map_add' x y := Prod.ext rfl (funext fun i ↦ (tail i).map_add (x.2 i) (y.2 i))
  map_mul' x y := Prod.ext rfl (funext fun i ↦ (tail i).map_mul (x.2 i) (y.2 i))
private abbrev m := internal (changeTotal tail)
private abbrev k (i : Bool) := internal (RingHom.prodMap (RingHom.id Base) (tail i))
private theorem mapsBase : m tail ≫ b A' = b A := RingObjCat.hom_ext rfl
private theorem factorBase (i : Bool) : k tail i ≫ a A' i = a A i := RingObjCat.hom_ext rfl
private theorem mapsFactors (i : Bool) : m tail ≫ p A' i = p A i ≫ k tail i :=
  RingObjCat.hom_ext rfl

end CospanMap

private def tailMap (i : Bool) : F × F →+* F := if i then RingHom.snd F F else RingHom.fst F F
private abbrev diagonal := internal (RingHom.prodMap (RingHom.id Base)
  ((RingHom.id F).prod (RingHom.id F)))
private def factorSections (i : Bool) :
    {s : D (Leg F) ⟶ D (Leg (F × F)) //
      s ≫ map (k tailMap i).hom = 𝟙 _ ∧ s ≫ map (a (F × F) i).hom = map (a F i).hom} :=
  ⟨map diagonal.hom, by
    constructor
    · apply firstOrderInfinitesimals.hom_ext
      rw [Category.assoc, map_ι, map_ι_assoc, Category.id_comp]
      cases i <;> rfl
    · apply firstOrderInfinitesimals.hom_ext
      rw [Category.assoc, map_ι, map_ι_assoc, map_ι]
      rfl⟩

private abbrev sectionMap := diskWidePullbackSectionOfFactors
  (condition (F × F)) (condition F) (carrierLimit (F × F)) (carrierLimit F)
    (k tailMap) (factorBase tailMap) (m tailMap) (mapsBase tailMap) (mapsFactors tailMap)
      factorSections

private def point {A : Type} [Ring A] (value : A) (h : value * value = 0) : T ⟶ D A :=
  lift (↾fun _ ↦ value) (ConcreteCategory.hom_ext _ _ fun _ ↦ h)
@[reassoc]
private theorem pointRead {A : Type} [Ring A] (value : A) (h : value * value = 0) :
    point value h ≫ ι A = ↾fun _ ↦ value := by unfold point; rw [lift_ι]

private def entries (i : Bool) : F := if i then 30 else 6
private theorem entrySq (i : Bool) : entries i * entries i = 0 := by cases i <;> decide
private def tuple : Total F := (2, entries)
private theorem tupleSq : tuple * tuple = 0 := Prod.ext (by decide) (funext entrySq)
private abbrev input := point tuple tupleSq

private abbrev targetIso := diskWidePullbackIso (condition F) (carrierLimit F)
private abbrev sourceIso := diskWidePullbackIso (condition (F × F)) (carrierLimit (F × F))
private abbrev targetArrows (i : Bool) := map (a F i).hom
private abbrev sourceArrows (i : Bool) := map (a (F × F) i).hom

private theorem sectionFactor (i : Bool) : sectionMap.val ≫ ι (Total (F × F)) ≫
    (p (F × F) i).hom = map (p F i).hom ≫ (factorSections i).val ≫ ι (Leg (F × F)) := by
  let native := WidePullback.lift (arrows := sourceArrows) (map (b F).hom)
    (fun j ↦ (𝟙 _ ≫ targetIso.hom ≫ WidePullback.π targetArrows j) ≫ (factorSections j).val)
    (by
      intro j
      simp only [Category.assoc, (factorSections j).property.2, WidePullback.π_arrow,
        diskWidePullbackIso_hom_base, Category.id_comp])
  change (native ≫ sourceIso.inv) ≫ ι (Total (F × F)) ≫ (p (F × F) i).hom = _
  rw [Category.assoc, diskWidePullbackIso_inv_π, WidePullback.lift_π_assoc,
    Category.id_comp, diskWidePullbackIso_hom_π, Category.assoc]

private theorem sectionBase : sectionMap.val ≫ ι (Total (F × F)) ≫ (b (F × F)).hom =
    map (b F).hom ≫ ι Base := by
  let native := WidePullback.lift (arrows := sourceArrows) (map (b F).hom)
    (fun j ↦ (𝟙 _ ≫ targetIso.hom ≫ WidePullback.π targetArrows j) ≫ (factorSections j).val)
    (by
      intro j
      simp only [Category.assoc, (factorSections j).property.2, WidePullback.π_arrow,
        diskWidePullbackIso_hom_base, Category.id_comp])
  change (native ≫ sourceIso.inv) ≫ ι (Total (F × F)) ≫ (b (F × F)).hom = _
  rw [Category.assoc, diskWidePullbackIso_inv_base, WidePullback.lift_base_assoc]

private theorem factorValue (i : Bool) : (input ≫ sectionMap.val ≫ ι (Total (F × F)) ≫
    (p (F × F) i).hom) PUnit.unit = (2, (entries i, entries i)) := by
  rw [sectionFactor]
  change (input ≫ map (p F i).hom ≫ map diagonal.hom ≫ ι (Leg (F × F))) PUnit.unit = _
  rw [map_ι, map_ι_assoc, pointRead_assoc]
  rfl

example : (input ≫ sectionMap.val ≫ ι (Total (F × F)) ≫ (b (F × F)).hom) PUnit.unit = 2 ∧
    (input ≫ sectionMap.val ≫ ι (Total (F × F)) ≫ (p (F × F) false).hom) PUnit.unit = (2, (6, 6)) ∧
    (input ≫ sectionMap.val ≫ ι (Total (F × F)) ≫ (p (F × F) true).hom) PUnit.unit =
      (2, (30, 30)) := by
  constructor
  · rw [sectionBase, map_ι, pointRead_assoc]
    rfl
  · exact ⟨factorValue false, factorValue true⟩

private theorem imageFactor (i : Bool) : (input ≫ sectionMap.val ≫ map (m tailMap).hom ≫
    ι (Total F) ≫ (p F i).hom) PUnit.unit = (2, entries i) := by
  have h : (m tailMap).hom ≫ (p F i).hom = (p (F × F) i).hom ≫ (k tailMap i).hom :=
    congrArg RingObjCat.Hom.hom (mapsFactors tailMap i)
  rw [map_ι_assoc, h]
  have image : (k tailMap i).hom (2, (entries i, entries i)) = (2, entries i) := by
    cases i <;> rfl
  exact (congrArg (fun value : Leg (F × F) ↦ (k tailMap i).hom value) (factorValue i)).trans image

example : (input ≫ sectionMap.val ≫ map (m tailMap).hom ≫
    ι (Total F) ≫ (b F).hom) PUnit.unit = 2 ∧
    (input ≫ sectionMap.val ≫ map (m tailMap).hom ≫
      ι (Total F) ≫ (p F false).hom) PUnit.unit = (2, 6) ∧
    (input ≫ sectionMap.val ≫ map (m tailMap).hom ≫
      ι (Total F) ≫ (p F true).hom) PUnit.unit = (2, 30) := by
  have h : (m tailMap).hom ≫ (b F).hom = (b (F × F)).hom := rfl
  constructor
  · rw [map_ι_assoc, h, sectionBase, map_ι, pointRead_assoc]
    rfl
  · exact ⟨imageFactor false, imageFactor true⟩

example : sectionMap.val ≫ map (m tailMap).hom = 𝟙 _ := sectionMap.property.1

private def identityPadding (i j : Bool) (_ : i ≠ j) :
    {v : D (Leg F) ⟶ D (Leg F) // v ≫ map (a F j).hom = map (a F i).hom} :=
  ⟨𝟙 _, Category.id_comp _⟩

example (i : Bool) : Nonempty {s : D (Leg F) ⟶ D (Leg (F × F)) //
    s ≫ map (k tailMap i).hom = 𝟙 _ ∧ s ≫ map (a (F × F) i).hom = map (a F i).hom} :=
  (nonempty_diskWidePullbackSection_iff (condition (F × F)) (condition F)
    (carrierLimit (F × F)) (carrierLimit F) (k tailMap) (factorBase tailMap)
    (m tailMap) (mapsBase tailMap) (mapsFactors tailMap) identityPadding).1 ⟨sectionMap⟩ i

private abbrev extracted (i : Bool) := diskWidePullbackFactorSection
  (condition (F × F)) (condition F) (carrierLimit (F × F)) (carrierLimit F)
    (k tailMap) (factorBase tailMap) (m tailMap) (mapsBase tailMap) (mapsFactors tailMap)
      i (identityPadding i) sectionMap

private theorem extractedCoord (i : Bool) : (extracted i).val ≫ ι (Leg (F × F)) =
    map diagonal.hom ≫ ι (Leg (F × F)) := by
  let family := paddedTargetFamily (g := a F) i (identityPadding i)
  let native := WidePullback.lift (arrows := targetArrows) (map (a F i).hom)
    (fun j ↦ (family j).val) (fun j ↦ (family j).property)
  let filled := native ≫ targetIso.inv
  have returns : filled ≫ map (p F i).hom = 𝟙 _ := by
    apply firstOrderInfinitesimals.hom_ext
    change ((native ≫ targetIso.inv) ≫ map (p F i).hom) ≫ ι (Leg F) = _
    rw [Category.assoc, map_ι, Category.assoc, diskWidePullbackIso_inv_π,
      WidePullback.lift_π_assoc]
    have hi : (family i).val = 𝟙 _ := by
      dsimp only [family, paddedTargetFamily]
      rw [dite_eq_left rfl]
    rw [hi]
  change ((filled ≫ sectionMap.val) ≫ sourceIso.hom ≫ WidePullback.π sourceArrows i) ≫
    ι (Leg (F × F)) = _
  rw [Category.assoc, diskWidePullbackIso_hom_π, map_ι, Category.assoc,
    sectionFactor, ← Category.assoc filled, returns, Category.id_comp]
  rfl

private def factorInput (i : Bool) : T ⟶ D (Leg F) :=
  point (2, entries i) (Prod.ext (by change (2 : Base) * 2 = 0; decide) (entrySq i))

private theorem extractedRead (i : Bool) : (factorInput i ≫ (extracted i).val ≫
    ι (Leg (F × F))) PUnit.unit = (2, (entries i, entries i)) := by
  rw [extractedCoord, map_ι, factorInput, pointRead_assoc]
  rfl

example : (factorInput false ≫ (extracted false).val ≫
    ι (Leg (F × F))) PUnit.unit = (2, (6, 6)) ∧
    (factorInput true ≫ (extracted true).val ≫ ι (Leg (F × F))) PUnit.unit = (2, (30, 30)) :=
  ⟨extractedRead false, extractedRead true⟩

private abbrev integerTail (_ : Bool) : ℤ →+* Base := Int.castRingHom Base
private def obstructed : Total Base := (2, fun _ ↦ 2)
private theorem obstructedSq : obstructed * obstructed = 0 := by
  refine Prod.ext (by decide) (funext fun _ ↦ ?_)
  change (2 : Base) * 2 = 0
  decide
private abbrev obstructedPoint := point obstructed obstructedSq

example : ¬ ∃ s : D (Total Base) ⟶ D (Total ℤ), s ≫ map (m integerTail).hom = 𝟙 _ := by
  rintro ⟨s, h⟩
  have targetValue : ((obstructedPoint ≫ s ≫ map (m integerTail).hom ≫
      ι (Total Base)) PUnit.unit).2 false = 2 := by
    have hp := congrArg (fun f : D (Total Base) ⟶ D (Total Base) ↦
      ((obstructedPoint ≫ f ≫ ι (Total Base)) PUnit.unit).2 false) h
    change ((obstructedPoint ≫ (s ≫ map (m integerTail).hom) ≫
      ι (Total Base)) PUnit.unit).2 false = _ at hp
    rw [Category.id_comp, pointRead] at hp
    change ((obstructedPoint ≫ (s ≫ map (m integerTail).hom) ≫
      ι (Total Base)) PUnit.unit).2 false = 2 at hp
    simpa only [Category.assoc] using hp
  let x : T ⟶ D (Total ℤ) := obstructedPoint ≫ s
  let value : ℤ := ((x ≫ ι (Total ℤ)) PUnit.unit).2 false
  have hsq : value * value = 0 :=
    congrArg (fun a : T ⟶ Total ℤ ↦ (a PUnit.unit).2 false) (comp_ι_mul_comp_ι (Total ℤ) x)
  have vanish : value = 0 := mul_self_eq_zero.mp hsq
  rw [map_ι] at targetValue
  change integerTail false value = 2 at targetValue
  rw [vanish, map_zero] at targetValue
  exact (by decide : (0 : Base) ≠ 2) targetValue

end SquareZeroWidePullbackFactorSectionsTest
