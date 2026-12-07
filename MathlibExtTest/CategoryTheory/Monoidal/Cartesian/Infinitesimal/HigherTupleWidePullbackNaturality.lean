/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackNaturality
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Changing the base and factors of a wide ring pullback

Reduction modulo `8` changes the base tuple `(4,12)` modulo `16` to `(4,4)`.
Reduction modulo `32` sends the factor tuples `(36,12)` and `(20,44)` modulo `64`
to `(4,12)` and `(20,12)`. The first factor retains a mixed product of `16`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleWidePullbackNaturalityTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev T := 𝟙_ Type
private abbrev D (U : Type) [CommRing U] := higherInfinitesimalsTuple U 2 2

private def internal {U V : Type} [CommRing U] [CommRing V] (f : U →+* V) :
    CommRingObjCat.mk U ⟶ CommRingObjCat.mk V where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun xy ↦ f.map_add xy.1 xy.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun xy ↦ f.map_mul xy.1 xy.2) }

section Carrier
variable {F B : Type} [CommRing F] [CommRing B] (d : F →+* B) (J : Type)

private abbrev arrows (_ : J) := CommRingCat.ofHom d
private abbrev carrier :=
  widePullback (CommRingCat.of B) (fun _ : J ↦ CommRingCat.of F) (arrows d J)
private abbrev base := internal (WidePullback.base (arrows d J)).hom
private abbrev factor (j : J) := internal (WidePullback.π (arrows d J) j).hom
private abbrev leg (_ : J) := internal d

private theorem cond (j : J) : (factor d J j).hom ≫ (leg d J j).hom = (base d J).hom :=
  congrArg ((forget CommRingCat).map) (WidePullback.π_arrow (arrows d J) j)

private def forgetDiagram :
    WidePullbackShape.wideCospan (CommRingCat.of B) (fun _ : J ↦ CommRingCat.of F)
        (arrows d J) ⋙ forget CommRingCat ≅
      WidePullbackShape.wideCospan B (fun _ : J ↦ F) (fun j ↦ (leg d J j).hom) :=
  NatIso.ofComponents (fun i ↦ by cases i <;> exact Iso.refl _) (by
    intro a b f
    cases a <;> cases b <;> cases f <;> rfl)

private def carrierLimit : IsLimit
    (WidePullbackCone.mk (base d J).hom (fun j ↦ (factor d J j).hom) (cond d J)) := by
  let s := (forget CommRingCat).mapCone
    (limit.cone (WidePullbackShape.wideCospan _ _ (arrows d J)))
  have hl := (IsLimit.postcomposeHomEquiv (forgetDiagram d J) s).symm
    (isLimitOfPreserves (forget CommRingCat) (limit.isLimit _))
  apply IsLimit.ofIsoLimit hl
  exact WidePullbackCone.ext (Iso.refl _)
    (by change (𝟙 (carrier d J : Type)) ≫ (base d J).hom = (base d J).hom ≫ 𝟙 B; simp)
    (fun j ↦ by
      change (𝟙 (carrier d J : Type)) ≫ (factor d J j).hom = (factor d J j).hom ≫ 𝟙 F
      simp)

private abbrev tupleLegs (j : J) := map 2 2 (leg d J j)
private abbrev diagram := WidePullbackShape.wideCospan (D B) (fun _ : J ↦ D F) (tupleLegs d J)
private abbrev tupleCone : WidePullbackCone (tupleLegs d J) := limit.cone (diagram d J)
private abbrev tupleLimit : IsLimit (tupleCone d J) := limit.isLimit (diagram d J)
private abbrev comparison := widePullbackRingIso 2 2 (leg d J) (base d J) (factor d J)
  (cond d J) (carrierLimit d J) (tupleCone d J) (tupleLimit d J)

private theorem actual_base : (comparison d J).hom ≫ (tupleCone d J).base =
    map 2 2 (base d J) := by
  let s := widePullbackRingCone 2 2 (leg d J) (base d J) (factor d J) (cond d J)
  change (tupleLimit d J).lift s ≫ (tupleCone d J).base = _
  exact (tupleLimit d J).fac s none

private theorem actual_factor (j : J) : (comparison d J).hom ≫ (tupleCone d J).π j =
    map 2 2 (factor d J j) := by
  let s := widePullbackRingCone 2 2 (leg d J) (base d J) (factor d J) (cond d J)
  change (tupleLimit d J).lift s ≫ (tupleCone d J).π j = _
  exact (tupleLimit d J).fac s (some j)
end Carrier

private abbrev ds := ZMod.castHom (by decide : 16 ∣ 64) (ZMod 16)
private abbrev dt := ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8)
private abbrev reduceB := ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)
private abbrev reduceF := ZMod.castHom (by decide : 32 ∣ 64) (ZMod 32)
private abbrev baseChange := internal reduceB
private abbrev factorChange {J : Type} (_ : J) := internal reduceF

private theorem commute {J : Type} (j : J) :
    leg ds J j ≫ baseChange = factorChange j ≫ leg dt J j := by
  apply CommRingObjCat.hom_ext
  apply ConcreteCategory.hom_ext
  have h : ∀ x : ZMod 64, reduceB (ds x) = dt (reduceF x) := by decide
  exact h

private abbrev g (J : Type) := widePullbackCarrierRingMap (base ds J) (factor ds J) (cond ds J)
  (base dt J) (factor dt J) (cond dt J) (carrierLimit dt J) baseChange factorChange commute

private def tupleChange (J : Type) : (tupleCone ds J).pt ⟶ (tupleCone dt J).pt :=
  WidePullbackCone.IsLimit.lift (tupleLimit dt J) ((tupleCone ds J).base ≫ map 2 2 baseChange)
    (fun j ↦ (tupleCone ds J).π j ≫ map 2 2 (factorChange j)) (fun j ↦ by
      rw [Category.assoc, ← map_comp, ← commute j, map_comp, ← Category.assoc,
        (tupleCone ds J).condition])

section Readback
variable (J : Type) (b : Fin 2 → ZMod 16) (v : J → Fin 2 → ZMod 64)
  (h : ∀ j i, ds (v j i) = b i)
  (hb : ∀ i j l, b i * b j * b l = 0) (hv : ∀ a i j l, v a i * v a j * v a l = 0)

private def raw (i : Fin 2) : T ⟶ (carrier ds J : Type) :=
  WidePullbackCone.IsLimit.lift (carrierLimit ds J) (↾fun _ ↦ b i) (fun j ↦ ↾fun _ ↦ v j i)
    (fun j ↦ ConcreteCategory.hom_ext _ _ (fun _ ↦ h j i))

@[reassoc]
private theorem raw_base (i : Fin 2) : raw J b v h i ≫ (base ds J).hom = (↾fun _ ↦ b i) :=
  WidePullbackCone.IsLimit.lift_base (carrierLimit ds J) _ _ _

@[reassoc]
private theorem raw_factor (i : Fin 2) (j : J) :
    raw J b v h i ≫ (factor ds J j).hom = (↾fun _ ↦ v j i) :=
  WidePullbackCone.IsLimit.lift_π (carrierLimit ds J) _ _ _ j

private def sourcePoint : T ⟶ D (carrier ds J : Type) :=
  lift _ 2 2 (raw J b v h) (by
    intro word
    rw [Fin.prod_univ_three]
    apply WidePullbackCone.IsLimit.hom_ext (carrierLimit ds J)
    · let π : (T ⟶ (carrier ds J : Type)) →+* (T ⟶ ZMod 16) :=
        ((yonedaCommRing.map (base ds J)).app (op T)).hom
      change π (_ * _ * _) = π 0
      rw [map_mul, map_mul, map_zero]
      simp only [show ∀ i, π (raw J b v h i) = (↾fun _ ↦ b i) from raw_base J b v h]
      exact ConcreteCategory.hom_ext _ _ (fun _ ↦ hb (word 0) (word 1) (word 2))
    · intro j
      let π : (T ⟶ (carrier ds J : Type)) →+* (T ⟶ ZMod 64) :=
        ((yonedaCommRing.map (factor ds J j)).app (op T)).hom
      change π (_ * _ * _) = π 0
      rw [map_mul, map_mul, map_zero]
      simp only [show ∀ i, π (raw J b v h i) = (↾fun _ ↦ v j i) from
        fun i ↦ raw_factor J b v h i j]
      exact ConcreteCategory.hom_ext _ _ (fun _ ↦ hv j (word 0) (word 1) (word 2)))

private abbrev left := sourcePoint J b v h hb hv ≫ map 2 2 (g J) ≫ (comparison dt J).hom
private abbrev right := sourcePoint J b v h hb hv ≫ (comparison ds J).hom ≫ tupleChange J

private theorem left_base (i : Fin 2) :
    (left J b v h hb hv ≫ (tupleCone dt J).base ≫ coord (ZMod 8) 2 2 i) PUnit.unit =
      reduceB (b i) := by
  have he : (g J).hom ≫ (base dt J).hom = (base ds J).hom ≫ baseChange.hom :=
    WidePullbackCone.IsLimit.lift_base (carrierLimit dt J) _ _ _
  simp only [Category.assoc]
  rw [← Category.assoc (comparison dt J).hom, actual_base, map_coord, map_coord_assoc, he,
    sourcePoint, lift_coord_assoc, raw_base_assoc]
  rfl

private theorem left_factor (j : J) (i : Fin 2) :
    (left J b v h hb hv ≫ (tupleCone dt J).π j ≫ coord (ZMod 32) 2 2 i) PUnit.unit =
      reduceF (v j i) := by
  have he : (g J).hom ≫ (factor dt J j).hom = (factor ds J j).hom ≫ (factorChange j).hom :=
    WidePullbackCone.IsLimit.lift_π (carrierLimit dt J) _ _ _ j
  simp only [Category.assoc]
  rw [← Category.assoc (comparison dt J).hom, actual_factor, map_coord, map_coord_assoc, he,
    sourcePoint, lift_coord_assoc, raw_factor_assoc]
  rfl

private theorem right_base (i : Fin 2) :
    (right J b v h hb hv ≫ (tupleCone dt J).base ≫ coord (ZMod 8) 2 2 i) PUnit.unit =
      reduceB (b i) := by
  have he : tupleChange J ≫ (tupleCone dt J).base = (tupleCone ds J).base ≫ map 2 2 baseChange :=
    WidePullbackCone.IsLimit.lift_base (tupleLimit dt J) _ _ _
  simp only [Category.assoc]
  rw [← Category.assoc (tupleChange J), he, Category.assoc, ← Category.assoc (comparison ds J).hom,
    actual_base, map_coord, map_coord_assoc, sourcePoint, lift_coord_assoc, raw_base_assoc]
  rfl

private theorem right_factor (j : J) (i : Fin 2) :
    (right J b v h hb hv ≫ (tupleCone dt J).π j ≫ coord (ZMod 32) 2 2 i) PUnit.unit =
      reduceF (v j i) := by
  have he : tupleChange J ≫ (tupleCone dt J).π j =
      (tupleCone ds J).π j ≫ map 2 2 (factorChange j) :=
    WidePullbackCone.IsLimit.lift_π (tupleLimit dt J) _ _ _ j
  simp only [Category.assoc]
  rw [← Category.assoc (tupleChange J), he, Category.assoc, ← Category.assoc (comparison ds J).hom,
    actual_factor, map_coord, map_coord_assoc, sourcePoint, lift_coord_assoc, raw_factor_assoc]
  rfl
end Readback

private def bval (i : Fin 2) : ZMod 16 := ![4, 12] i
private def fval (j i : Fin 2) : ZMod 64 := ![![36, 12], ![20, 44]] j i
private theorem bc : ∀ i j l, bval i * bval j * bval l = 0 := by decide
private theorem fc : ∀ j i l m, fval j i * fval j l * fval j m = 0 := by decide
private theorem ok : ∀ j i, ds (fval j i) = bval i := by decide
private abbrev leftPoint := left (Fin 2) bval fval ok bc fc
private abbrev rightPoint := right (Fin 2) bval fval ok bc fc
private abbrev readB (x : T ⟶ (tupleCone dt (Fin 2)).pt) (i : Fin 2) : ZMod 8 :=
  (x ≫ (tupleCone dt (Fin 2)).base ≫ coord (ZMod 8) 2 2 i) PUnit.unit
private abbrev readF (x : T ⟶ (tupleCone dt (Fin 2)).pt) (j i : Fin 2) : ZMod 32 :=
  (x ≫ (tupleCone dt (Fin 2)).π j ≫ coord (ZMod 32) 2 2 i) PUnit.unit

example : readB leftPoint 1 = 4 ∧ readF leftPoint 0 0 = 4 ∧ readF leftPoint 1 0 = 20 ∧
    readF leftPoint 0 0 * readF leftPoint 0 1 = 16 := by
  refine ⟨(left_base (Fin 2) bval fval ok bc fc 1).trans (by decide),
    (left_factor (Fin 2) bval fval ok bc fc 0 0).trans (by decide),
    (left_factor (Fin 2) bval fval ok bc fc 1 0).trans (by decide), ?_⟩
  exact (congrArg₂ (· * ·) (left_factor (Fin 2) bval fval ok bc fc 0 0)
    (left_factor (Fin 2) bval fval ok bc fc 0 1)).trans (by decide)

example : readB rightPoint 1 = 4 ∧ readF rightPoint 0 0 = 4 ∧ readF rightPoint 1 0 = 20 ∧
    readF rightPoint 0 0 * readF rightPoint 0 1 = 16 := by
  refine ⟨(right_base (Fin 2) bval fval ok bc fc 1).trans (by decide),
    (right_factor (Fin 2) bval fval ok bc fc 0 0).trans (by decide),
    (right_factor (Fin 2) bval fval ok bc fc 1 0).trans (by decide), ?_⟩
  exact (congrArg₂ (· * ·) (right_factor (Fin 2) bval fval ok bc fc 0 0)
    (right_factor (Fin 2) bval fval ok bc fc 0 1)).trans (by decide)

example (J : Type) : map 2 2 (g J) ≫ (comparison dt J).hom =
    (comparison ds J).hom ≫ tupleChange J :=
  widePullbackRingIso_naturality (base ds J) (factor ds J) (cond ds J)
    (base dt J) (factor dt J) (cond dt J) (carrierLimit dt J) baseChange factorChange commute
    2 2 (carrierLimit ds J) (tupleCone ds J) (tupleLimit ds J) (tupleCone dt J) (tupleLimit dt J)

private def emptyValue (j : Fin 0) : Fin 2 → ZMod 64 := j.elim0

example :
    (left (Fin 0) bval emptyValue (fun j ↦ j.elim0) bc (fun j ↦ j.elim0) ≫
      (tupleCone dt (Fin 0)).base ≫ coord (ZMod 8) 2 2 1) PUnit.unit = 4 ∧
    (right (Fin 0) bval emptyValue (fun j ↦ j.elim0) bc (fun j ↦ j.elim0) ≫
      (tupleCone dt (Fin 0)).base ≫ coord (ZMod 8) 2 2 1) PUnit.unit = 4 :=
  ⟨(left_base (Fin 0) bval emptyValue _ bc _ 1).trans (by decide),
    (right_base (Fin 0) bval emptyValue _ bc _ 1).trans (by decide)⟩

end HigherTupleWidePullbackNaturalityTest
