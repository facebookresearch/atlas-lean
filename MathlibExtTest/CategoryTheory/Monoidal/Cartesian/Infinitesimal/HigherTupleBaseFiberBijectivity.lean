/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberBijectivity
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberFactorMap
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberFactorMap
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiber

/-!
Modulo reduction can identify different lifts over an attained base. At a
second base there is a target lift but no source lift, so the induced map is
injective but not surjective.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleBaseFiberBijectivityTests

open HigherTupleBaseFiberTests (Base T D internalMap point point_read)
open HigherTupleBaseFiberFactorMapTest (P f b p condition carrierLimit)
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev tupleLim (I : Type) {M : Type} [CommRing M] (r : M →+* Base) :=
  widePullbackRingIsLimit 2 2 (f I r) (b I r) (p I r) (condition I r) (carrierLimit I r)

private theorem liftComp {M N : Type} [CommRing M] [CommRing N] (I : Type)
    (r : M →+* Base) (s : N →+* Base) (m : M →+* N) (h : s.comp m = r) (i : I) :
    internalMap m ≫ f I s i = f I r i := by
  apply CommRingObjCat.hom_ext
  apply ConcreteCategory.ext_apply
  intro z
  exact DFunLike.congr_fun h z

private abbrev Mod64 := ZMod 64
private abbrev Mod32 := ZMod 32
private abbrev r64 : Mod64 →+* Base := ZMod.castHom (by decide : 8 ∣ 64) Base
private abbrev r32 : Mod32 →+* Base := ZMod.castHom (by decide : 8 ∣ 32) Base
private abbrev to32 : Mod64 →+* Mod32 := ZMod.castHom (by decide : 32 ∣ 64) Mod32
private theorem over32 : r32.comp to32 = r64 :=
  ZMod.castHom_comp (by decide : 8 ∣ 32) (by decide : 32 ∣ 64)
private abbrev I := Fin 2
private abbrev m32 := ringLift (condition I r64) (carrierLimit I r32)
  (fun _ ↦ internalMap to32) (liftComp I r64 r32 to32 over32)

private def aValues (_ : Fin 2) : Base := 4
private theorem aWords : ∀ i j l, aValues i * aValues j * aValues l = 0 := by decide
private abbrev a := point aValues aWords
private def values (different : Bool) (i j : Fin 2) : Mod64 :=
  (if i = 0 then (if different then ![36, 4] else ![4, 4]) else ![12, 20]) j
private theorem words : ∀ v i j l m, values v i j * values v i l * values v i m = 0 := by decide
private theorem overBase : ∀ v i j, r64 (values v i j) = aValues j := by decide
private abbrev point64 (v : Bool) (i : I) := point (S := Mod64) (values v i) (words v i)

private theorem legs (v : Bool) (i : I) : point64 v i ≫ map 2 2 (f I r64 i) = a := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.ext_apply
  intro u
  cases u
  rw [Category.assoc, map_coord, ← Category.assoc]
  change r64 ((point64 v i ≫ coord Mod64 2 2 j) PUnit.unit) =
    (a ≫ coord Base 2 2 j) PUnit.unit
  rw [point_read, point_read]
  exact overBase v i j

private def src (v : Bool) : T ⟶ D (P I r64) :=
  WidePullbackCone.IsLimit.lift (tupleLim I r64) a (point64 v) (legs v)
private def out (v : Bool) : T ⟶ D (P I r32) := src v ≫ map 2 2 m32

private theorem srcProj (v : Bool) (i : I) :
    src v ≫ map 2 2 (p I r64 i) = point64 v i :=
  WidePullbackCone.IsLimit.lift_π (tupleLim I r64) _ _ _ i
private theorem outProj (v : Bool) (i : I) :
    out v ≫ map 2 2 (p I r32 i) = point64 v i ≫ map 2 2 (internalMap to32) := by
  have hp : m32.hom ≫ (p I r32 i).hom = (p I r64 i).hom ≫ (internalMap to32).hom :=
    WidePullbackCone.IsLimit.lift_π (carrierLimit I r32) _ _ _ i
  have h : map 2 2 m32 ≫ map 2 2 (p I r32 i) =
      map 2 2 (p I r64 i) ≫ map 2 2 (internalMap to32) :=
    (map_comp 2 2 _ _).symm.trans
      ((congrArg (map 2 2) (CommRingObjCat.hom_ext hp)).trans (map_comp 2 2 _ _))
  rw [out, Category.assoc, h, ← Category.assoc, srcProj]

private theorem outBase (v : Bool) : out v ≫ map 2 2 (b I r32) = a := by
  have hb : m32.hom ≫ (b I r32).hom = (b I r64).hom :=
    WidePullbackCone.IsLimit.lift_base (carrierLimit I r32) _ _ _
  have h : map 2 2 m32 ≫ map 2 2 (b I r32) = map 2 2 (b I r64) :=
    (map_comp 2 2 _ _).symm.trans (congrArg (map 2 2) (CommRingObjCat.hom_ext hb))
  rw [out, Category.assoc, h]
  exact WidePullbackCone.IsLimit.lift_base (tupleLim I r64) _ _ _

private theorem outCoord (v : Bool) (i j : Fin 2) :
    ((out v ≫ map 2 2 (p I r32 i)) ≫ coord Mod32 2 2 j) PUnit.unit =
      to32 (values v i j) := by
  rw [outProj, Category.assoc, map_coord, ← Category.assoc]
  change to32 ((point64 v i ≫ coord Mod64 2 2 j) PUnit.unit) = _
  rw [point_read]

/-- The genuine output retains a nonzero mixed product at the changed factor. -/
example : ((out true ≫ map 2 2 (p I r32 0)) ≫ coord Mod32 2 2 0) PUnit.unit *
      ((out true ≫ map 2 2 (p I r32 0)) ≫ coord Mod32 2 2 1) PUnit.unit = 16 := by
  rw [outCoord, outCoord]
  decide

/-- The changed lift is detected in the source but not by the native output map. -/
private theorem collision : src false ≠ src true ∧ out false = out true := by
  constructor
  · intro e
    have h := congrArg (fun z : T ⟶ D (P I r64) ↦
      ((z ≫ map 2 2 (p I r64 0)) ≫ coord Mod64 2 2 0) PUnit.unit) e
    change ((src false ≫ map 2 2 (p I r64 0)) ≫ coord Mod64 2 2 0) PUnit.unit =
      ((src true ≫ map 2 2 (p I r64 0)) ≫ coord Mod64 2 2 0) PUnit.unit at h
    rw [srcProj, srcProj, point_read, point_read] at h
    exact (by decide : (4 : Mod64) ≠ 36) h
  · apply WidePullbackCone.IsLimit.hom_ext (tupleLim I r32)
    · change out false ≫ map 2 2 (b I r32) = out true ≫ map 2 2 (b I r32)
      rw [outBase, outBase]
    · intro i
      change out false ≫ map 2 2 (p I r32 i) = out true ≫ map 2 2 (p I r32 i)
      apply hom_ext Mod32 2 2
      intro j
      apply ConcreteCategory.ext_apply
      intro t
      cases t
      rw [outCoord, outCoord]
      exact (by decide : ∀ i j, to32 (values false i j) = to32 (values true i j)) i j

private abbrev Source32 := {z : T ⟶ D (P I r64) // z ≫ map 2 2 (b I r64) = a}
private abbrev Target32 := {z : T ⟶ D (P I r32) // z ≫ map 2 2 (b I r32) = a}
private def attained (v : Bool) : Source32 :=
  ⟨src v, WidePullbackCone.IsLimit.lift_base (tupleLim I r64) _ _ _⟩
private def actual32 (z : Source32) : Target32 :=
  ⟨z.val ≫ map 2 2 m32, by rw [Category.assoc, tupleLift_base, z.property]⟩

example : ¬Function.Injective actual32 := by
  intro h
  have e : actual32 (attained false) = actual32 (attained true) := Subtype.ext collision.2
  exact collision.1 (congrArg Subtype.val (h e))

private abbrev Small := ZMod 16
private abbrev r16 : Small →+* Base := ZMod.castHom (by decide : 8 ∣ 16) Base
private abbrev r8 : Base →+* Base := RingHom.id Base
private abbrev J := Fin 1
private abbrev m8 := ringLift (condition J r16) (carrierLimit J r8)
  (fun _ ↦ internalMap r16) (liftComp J r16 r8 r16 (RingHom.id_comp r16))
private def badValues : Fin 2 → Base := ![2, 4]
private theorem badWords : ∀ i j l, badValues i * badValues j * badValues l = 0 := by decide
private abbrev bad := point badValues badWords
private abbrev EmptySource := {z : T ⟶ D (P J r16) // z ≫ map 2 2 (b J r16) = bad}
private abbrev AttainedTarget := {z : T ⟶ D (P J r8) // z ≫ map 2 2 (b J r8) = bad}

private def target : AttainedTarget := by
  have h (i : J) : bad ≫ map 2 2 (f J r8 i) = bad := by
    have e : f J r8 i = 𝟙 (CommRingObjCat.mk Base) :=
      CommRingObjCat.hom_ext (ConcreteCategory.ext_apply fun _ ↦ rfl)
    rw [e, map_id, Category.comp_id]
  exact ⟨WidePullbackCone.IsLimit.lift (tupleLim J r8) bad (fun _ ↦ bad) h,
    WidePullbackCone.IsLimit.lift_base (tupleLim J r8) _ _ _⟩

example (j : Fin 2) :
    ((target.val ≫ map 2 2 (b J r8)) ≫ coord Base 2 2 j) PUnit.unit = badValues j := by
  rw [target.property]
  exact point_read _ _ _

private theorem no_source (x : EmptySource) : False := by
  let z : T ⟶ D Small := x.val ≫ map 2 2 (p J r16 0)
  let c : Small := (z ≫ coord Small 2 2 0) PUnit.unit
  have hc := ConcreteCategory.congr_hom (prod_coord Small 2 2 z (fun _ ↦ (0 : Fin 2))) PUnit.unit
  rw [Fin.prod_univ_three] at hc
  have cube : c * c * c = 0 := hc
  have hz : z ≫ map 2 2 (f J r16 0) = bad := by
    have h : map 2 2 (p J r16 0) ≫ map 2 2 (f J r16 0) = map 2 2 (b J r16) :=
      (map_comp 2 2 _ _).symm.trans
        (congrArg (map 2 2) (CommRingObjCat.hom_ext (condition J r16 0)))
    change (x.val ≫ map 2 2 (p J r16 0)) ≫ map 2 2 (f J r16 0) = bad
    rw [Category.assoc, h, x.property]
  have h := congrArg (fun w : T ⟶ D Base ↦ (w ≫ coord Base 2 2 0) PUnit.unit) hz
  change ((z ≫ map 2 2 (f J r16 0)) ≫ coord Base 2 2 0) PUnit.unit =
    (bad ≫ coord Base 2 2 0) PUnit.unit at h
  rw [Category.assoc, map_coord, ← Category.assoc, point_read] at h
  have finite : ∀ i : Fin 16, let z' : Small := ZMod.finEquiv 16 i
      z' * z' * z' = 0 → r16 z' ≠ 2 := by decide
  obtain ⟨i, hi⟩ := (ZMod.finEquiv 16).surjective c
  exact finite i (hi ▸ cube) (hi ▸ h)

private def actual (x : EmptySource) : AttainedTarget :=
  ⟨x.val ≫ map 2 2 m8, by
    rw [Category.assoc, tupleLift_base, x.property]⟩

/-- The target is attained even though the original source fiber is empty. -/
example : Function.Injective actual ∧ ¬Function.Surjective actual := by
  refine ⟨fun x _ _ ↦ (no_source x).elim, ?_⟩
  intro h
  obtain ⟨x, _⟩ := h target
  exact no_source x

end HigherTupleBaseFiberBijectivityTests
