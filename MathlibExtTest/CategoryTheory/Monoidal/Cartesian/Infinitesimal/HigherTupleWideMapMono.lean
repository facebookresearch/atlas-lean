/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideMapMono
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberFactorMap
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiber
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberFactorMap

/-!
Reduction modulo 192 to 64 detects cubic-zero tuples. Reduction modulo 216
to 72 instead identifies two different cubic-zero tuples over the same
nonzero base, even though their changed coordinates are not square-zero.
-/


noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWideMapMonoTests

open HigherTupleBaseFiberTests (Base T D internalMap point point_read)
attribute [local instance] PointwiseRingTest.typeCommRingObj

open HigherTupleBaseFiberFactorMapTest (P f b p condition carrierLimit)

variable (I : Type)

private theorem overReduction {U V : Type} [CommRing U] [CommRing V]
    (f₀ : U →+* Base) (g₀ : V →+* Base) (r₀ : U →+* V) (h : g₀.comp r₀ = f₀)
    (i : I) : internalMap r₀ ≫ f I g₀ i = f I f₀ i := by
  apply CommRingObjCat.hom_ext
  apply ConcreteCategory.ext_apply
  intro z
  exact DFunLike.congr_fun h z

private abbrev R192 := ZMod 192
private abbrev R64 := ZMod 64
private abbrev b192 : R192 →+* Base := ZMod.castHom (by decide : 8 ∣ 192) Base
private abbrev b64 : R64 →+* Base := ZMod.castHom (by decide : 8 ∣ 64) Base
private abbrev r64 : R192 →+* R64 := ZMod.castHom (by decide : 64 ∣ 192) R64
private abbrev r3 : R192 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 192) (ZMod 3)

private theorem reducedCubic (x : R192) (hx : x ^ 3 = 0) : r3 x = 0 := by
  have h : (r3 x) ^ 3 = 0 := by rw [← map_pow, hx, map_zero]
  have finite : ∀ i : Fin 3, (ZMod.finEquiv 3 i) ^ 3 = 0 → ZMod.finEquiv 3 i = 0 :=
    by decide
  obtain ⟨i, hi⟩ := (ZMod.finEquiv 3).surjective (r3 x)
  rw [← hi] at h ⊢
  exact finite i h

private theorem residueInjects {x y : R192} (hx : x ^ 3 = 0) (hy : y ^ 3 = 0)
    (h : r64 x = r64 y) : x = y := by
  have h₃ : r3 x = r3 y := (reducedCubic x hx).trans (reducedCubic y hy).symm
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective y
  rw [map_intCast, map_intCast] at h h₃
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub u v 192).mpr
    (Int.coe_lcm_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub u v 64).mp h)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub u v 3).mp h₃))

private theorem factorMono : Mono (map 2 2 (internalMap r64)) := by
  refine ⟨fun {U} x y h ↦ ?_⟩
  apply hom_ext R192 2 2
  intro j
  apply ConcreteCategory.ext_apply
  intro t
  have hxy := congrArg (fun a : U ⟶ D R64 ↦ a ≫ coord R64 2 2 j) h
  rw [Category.assoc, Category.assoc, map_coord, ← Category.assoc, ← Category.assoc] at hxy
  have cube (u : U ⟶ D R192) : ((u ≫ coord R192 2 2 j) t) ^ 3 = 0 := by
    have h := prod_coord R192 2 2 u (fun _ ↦ j)
    rw [Fin.prod_univ_three] at h
    rw [pow_succ, pow_two]
    exact ConcreteCategory.congr_hom h t
  exact residueInjects (cube x) (cube y) (ConcreteCategory.congr_hom hxy t)

private abbrev J := Fin 2
private abbrev positiveCompat := overReduction J b192 b64 r64
  (ZMod.castHom_comp (by decide : 8 ∣ 64) (by decide : 64 ∣ 192))
private abbrev positiveMap := ringLift (condition J b192) (carrierLimit J b64)
  (fun _ ↦ internalMap r64) positiveCompat

example : Mono (map 2 2 positiveMap) := by
  obtain ⟨φ, _, he, hm⟩ := mono_widePullbackRingTupleMap_iff (condition J b192)
    (carrierLimit J b64) (fun _ ↦ internalMap r64) positiveCompat 2 2 (carrierLimit J b192)
  have eq : φ = positiveMap := CommRingObjCat.hom_ext he
  rw [← eq]
  exact hm.mpr fun _ ↦ factorMono

open HigherTupleBaseFiberFactorMapTest (source oldVal x oldTupleLimit) in
private theorem positiveRead (i : J) (j : Fin 2) :
    (HigherTupleBaseFiberFactorMapTest.source ≫ map 2 2 positiveMap ≫
      map 2 2 (p J b64 i) ≫ coord R64 2 2 j) PUnit.unit =
      r64 (HigherTupleBaseFiberFactorMapTest.oldVal i j) := by
  have hp : positiveMap.hom ≫ (p J b64 i).hom = (p J b192 i).hom ≫ (internalMap r64).hom :=
    WidePullbackCone.IsLimit.lift_π (carrierLimit J b64) _ _ _ i
  have h : map 2 2 positiveMap ≫ map 2 2 (p J b64 i) =
      map 2 2 (p J b192 i) ≫ map 2 2 (internalMap r64) :=
    (map_comp 2 2 _ _).symm.trans
      ((congrArg (map 2 2) (CommRingObjCat.hom_ext hp)).trans (map_comp 2 2 _ _))
  have hs : source ≫ map 2 2 (p J b192 i) = x i :=
    WidePullbackCone.IsLimit.lift_π oldTupleLimit _ _ _ i
  rw [← Category.assoc (map 2 2 positiveMap), h, Category.assoc, ← Category.assoc source, hs,
    map_coord, ← Category.assoc]
  change r64 ((x i ≫ coord R192 2 2 j) PUnit.unit) = _
  rw [point_read]

/-- The actual monic tuple map has a noninjective underlying factor ring reduction. -/
example : ¬Function.Injective r64 ∧
    (HigherTupleBaseFiberFactorMapTest.source ≫ map 2 2 positiveMap ≫
      map 2 2 (p J b64 0) ≫ coord R64 2 2 0) PUnit.unit = 44 ∧
    (HigherTupleBaseFiberFactorMapTest.source ≫ map 2 2 positiveMap ≫
      map 2 2 (p J b64 1) ≫ coord R64 2 2 0) PUnit.unit = 20 := by
  refine ⟨fun h ↦ (by decide : (64 : R192) ≠ 0) (h (by decide : r64 64 = r64 0)), ?_⟩
  rw [positiveRead, positiveRead]
  decide

private abbrev R216 := ZMod 216
private abbrev R72 := ZMod 72
private abbrev b216 : R216 →+* Base := ZMod.castHom (by decide : 8 ∣ 216) Base
private abbrev b72 : R72 →+* Base := ZMod.castHom (by decide : 8 ∣ 72) Base
private abbrev r72 : R216 →+* R72 := ZMod.castHom (by decide : 72 ∣ 216) R72
private abbrev negativeCompat := overReduction J b216 b72 r72
  (ZMod.castHom_comp (by decide : 8 ∣ 72) (by decide : 72 ∣ 216))
private abbrev negativeMap := ringLift (condition J b216) (carrierLimit J b72)
  (fun _ ↦ internalMap r72) negativeCompat

private def baseValue (_ : Fin 2) : Base := 6
private def entries (alt : Bool) (i : J) : Fin 2 → R216 :=
  if i = 0 then (if alt then ![78, 6] else ![6, 6]) else ![150, 6]
private theorem baseWords : ∀ a b c, baseValue a * baseValue b * baseValue c = 0 := by decide
private theorem allWords : ∀ alt i a b c, entries alt i a * entries alt i b * entries alt i c = 0 :=
  by decide
private theorem overBase : ∀ alt i j, b216 (entries alt i j) = baseValue j := by decide
private abbrev base := point baseValue baseWords
private abbrev legs (alt : Bool) (i : J) := point (entries alt i) (allWords alt i)

private theorem legBase (alt : Bool) (i : J) : legs alt i ≫ map 2 2 (f J b216 i) = base := by
  apply hom_ext Base 2 2
  intro j
  rw [Category.assoc, map_coord, ← Category.assoc]
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  change b216 ((legs alt i ≫ coord R216 2 2 j) PUnit.unit) =
    (base ≫ coord Base 2 2 j) PUnit.unit
  rw [point_read, point_read]
  exact overBase alt i j

private abbrev srcLimit := widePullbackRingIsLimit 2 2 (f J b216) (b J b216) (p J b216)
  (condition J b216) (carrierLimit J b216)
private abbrev tgtLimit := widePullbackRingIsLimit 2 2 (f J b72) (b J b72) (p J b72)
  (condition J b72) (carrierLimit J b72)
private abbrev sourcePoint (alt : Bool) : T ⟶ D (P J b216) :=
  WidePullbackCone.IsLimit.lift srcLimit base (legs alt) (legBase alt)
private abbrev targetPoint (alt : Bool) : T ⟶ D (P J b72) :=
  sourcePoint alt ≫ map 2 2 negativeMap

private theorem sourceLeg (alt : Bool) (i : J) :
    sourcePoint alt ≫ map 2 2 (p J b216 i) = legs alt i :=
  WidePullbackCone.IsLimit.lift_π srcLimit _ _ _ i
private theorem targetLeg (alt : Bool) (i : J) : targetPoint alt ≫ map 2 2 (p J b72 i) =
    legs alt i ≫ map 2 2 (internalMap r72) := by
  have hp : negativeMap.hom ≫ (p J b72 i).hom = (p J b216 i).hom ≫ (internalMap r72).hom :=
    WidePullbackCone.IsLimit.lift_π (carrierLimit J b72) _ _ _ i
  have h : map 2 2 negativeMap ≫ map 2 2 (p J b72 i) =
      map 2 2 (p J b216 i) ≫ map 2 2 (internalMap r72) :=
    (map_comp 2 2 _ _).symm.trans
      ((congrArg (map 2 2) (CommRingObjCat.hom_ext hp)).trans (map_comp 2 2 _ _))
  dsimp only [targetPoint]
  rw [Category.assoc, h, ← Category.assoc, sourceLeg]

private theorem readTarget (alt : Bool) (i : J) (j : Fin 2) :
    ((targetPoint alt ≫ map 2 2 (p J b72 i)) ≫ coord R72 2 2 j) PUnit.unit =
      r72 (entries alt i j) := by
  rw [targetLeg, Category.assoc, map_coord, ← Category.assoc]
  change r72 ((legs alt i ≫ coord R216 2 2 j) PUnit.unit) = _
  rw [point_read]

private theorem readSource (alt : Bool) :
    ((sourcePoint alt ≫ map 2 2 (p J b216 0)) ≫ coord R216 2 2 0) PUnit.unit =
      entries alt 0 0 := by
  rw [sourceLeg, point_read]

/-- The changed coordinates are distinct and not square-zero; both output reads are six. -/
example :
    (((sourcePoint false ≫ map 2 2 (p J b216 0)) ≫ coord R216 2 2 0) PUnit.unit) ^ 2 ≠ 0 ∧
    (((sourcePoint true ≫ map 2 2 (p J b216 0)) ≫ coord R216 2 2 0) PUnit.unit) ^ 2 ≠ 0 ∧
    ((targetPoint false ≫ map 2 2 (p J b72 0)) ≫ coord R72 2 2 0) PUnit.unit = 6 ∧
    ((targetPoint true ≫ map 2 2 (p J b72 0)) ≫ coord R72 2 2 0) PUnit.unit = 6 := by
  rw [readSource, readSource, readTarget, readTarget]
  decide

example : ¬ Mono (map 2 2 negativeMap) := by
  intro h
  have collide : targetPoint false = targetPoint true := by
    apply WidePullbackCone.IsLimit.hom_ext tgtLimit
    · change (sourcePoint false ≫ map 2 2 negativeMap) ≫ map 2 2 (b J b72) =
        (sourcePoint true ≫ map 2 2 negativeMap) ≫ map 2 2 (b J b72)
      have hb : negativeMap.hom ≫ (b J b72).hom = (b J b216).hom :=
        WidePullbackCone.IsLimit.lift_base (carrierLimit J b72) _ _ _
      have lift_base : map 2 2 negativeMap ≫ map 2 2 (b J b72) = map 2 2 (b J b216) :=
        (map_comp 2 2 _ _).symm.trans (congrArg (map 2 2) (CommRingObjCat.hom_ext hb))
      rw [Category.assoc, Category.assoc, lift_base]
      exact (WidePullbackCone.IsLimit.lift_base srcLimit _ _ _).trans
        (WidePullbackCone.IsLimit.lift_base srcLimit _ _ _).symm
    · intro i
      change targetPoint false ≫ map 2 2 (p J b72 i) = targetPoint true ≫ map 2 2 (p J b72 i)
      apply hom_ext R72 2 2
      intro c
      apply ConcreteCategory.ext_apply
      intro t
      cases t
      rw [readTarget, readTarget]
      exact (by decide : ∀ i c, r72 (entries false i c) = r72 (entries true i c)) i c
  have e := h.right_cancellation _ _ collide
  have hc := congrArg (fun v : T ⟶ D (P J b216) ↦
    ((v ≫ map 2 2 (p J b216 0)) ≫ coord R216 2 2 0) PUnit.unit) e
  rw [readSource, readSource] at hc
  exact (by decide : entries false 0 0 ≠ entries true 0 0) hc

/-- The same carrier map is monic at order zero: every original coordinate is zero. -/
example : Mono (map 0 2 negativeMap) := by
  refine ⟨fun {U} x y _ ↦ hom_ext (P J b216) 0 2 fun c ↦ ?_⟩
  have vanish (w : U ⟶ higherInfinitesimalsTuple (P J b216) 0 2) :
      w ≫ coord (P J b216) 0 2 c = 0 := by
    simpa only [zero_add, pow_one] using coord_pow (P J b216) 0 2 w c
  exact (vanish x).trans (vanish y).symm

/-- Direct cancellation of the actual modulo-192 to modulo-64 tuple map. -/
example : Mono (map 2 2 positiveMap) := by
  refine ⟨fun {U} x y h ↦ ?_⟩
  let sourceLimit := widePullbackRingIsLimit 2 2 (f J b192) (b J b192) (p J b192)
    (condition J b192) (carrierLimit J b192)
  have hb : positiveMap.hom ≫ (b J b64).hom = (b J b192).hom :=
    WidePullbackCone.IsLimit.lift_base (carrierLimit J b64) _ _ _
  have baseLeg : map 2 2 positiveMap ≫ map 2 2 (b J b64) = map 2 2 (b J b192) :=
    (map_comp 2 2 _ _).symm.trans (congrArg (map 2 2) (CommRingObjCat.hom_ext hb))
  apply WidePullbackCone.IsLimit.hom_ext sourceLimit
  · change x ≫ map 2 2 (b J b192) = y ≫ map 2 2 (b J b192)
    simpa only [Category.assoc, baseLeg] using
      congrArg (fun z : U ⟶ D (P J b64) ↦ z ≫ map 2 2 (b J b64)) h
  · intro i
    change x ≫ map 2 2 (p J b192 i) = y ≫ map 2 2 (p J b192 i)
    have hp : positiveMap.hom ≫ (p J b64 i).hom = (p J b192 i).hom ≫ (internalMap r64).hom :=
      WidePullbackCone.IsLimit.lift_π (carrierLimit J b64) _ _ _ i
    have factorLeg : map 2 2 positiveMap ≫ map 2 2 (p J b64 i) =
        map 2 2 (p J b192 i) ≫ map 2 2 (internalMap r64) :=
      (map_comp 2 2 _ _).symm.trans
        ((congrArg (map 2 2) (CommRingObjCat.hom_ext hp)).trans (map_comp 2 2 _ _))
    apply factorMono.right_cancellation
    simpa only [Category.assoc, factorLeg] using
      congrArg (fun z : U ⟶ D (P J b64) ↦ z ≫ map 2 2 (p J b64 i)) h

section EmptyFactors

open HigherTupleBaseFiberFactorMapTest (E induced inducedBase aEmpty)

private abbrev emptyMap := induced E
private abbrev emptySourceLimit := widePullbackRingIsLimit 2 2 (f E b192) (b E b192)
  (p E b192) (condition E b192) (carrierLimit E b192)

private theorem emptyBaseLeg : map 2 2 emptyMap ≫ map 2 2 (b E b64) = map 2 2 (b E b192) :=
  (map_comp 2 2 _ _).symm.trans (congrArg (map 2 2) (CommRingObjCat.hom_ext (inducedBase E)))

private theorem emptyRead {U : Type} (x : U ⟶ D (P E b192)) :
    (x ≫ map 2 2 emptyMap) ≫ map 2 2 (b E b64) = x ≫ map 2 2 (b E b192) :=
  (Category.assoc x (map 2 2 emptyMap) (map 2 2 (b E b64))).trans
    (congrArg (fun g : D (P E b192) ⟶ D Base ↦ x ≫ g) emptyBaseLeg)

/-- At any stage the actual empty-factor map cancels through the base alone. -/
example : Mono (map 2 2 emptyMap) := by
  refine ⟨fun {U} x y h ↦ ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext emptySourceLimit
  · change x ≫ map 2 2 (b E b192) = y ≫ map 2 2 (b E b192)
    exact (emptyRead x).symm.trans
      ((congrArg (fun z : U ⟶ D (P E b64) ↦ z ≫ map 2 2 (b E b64)) h).trans (emptyRead y))
  · intro i
    exact i.elim0

/-- The retained base tuple `(2,6)` determines a unique source point. -/
example : ∃! x : T ⟶ D (P E b192),
    (x ≫ map 2 2 emptyMap) ≫ map 2 2 (b E b64) = aEmpty := by
  let z : T ⟶ D (P E b192) := WidePullbackCone.IsLimit.lift emptySourceLimit aEmpty
    (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  have hz : z ≫ map 2 2 (b E b192) = aEmpty :=
    WidePullbackCone.IsLimit.lift_base emptySourceLimit _ _ _
  refine ⟨z, ?_, fun w hw ↦ ?_⟩
  · exact (emptyRead z).trans hz
  · apply WidePullbackCone.IsLimit.hom_ext emptySourceLimit
    · change w ≫ map 2 2 (b E b192) = z ≫ map 2 2 (b E b192)
      rw [hz]
      exact (emptyRead w).symm.trans hw
    · intro i
      exact i.elim0

end EmptyFactors

end HigherTupleWideMapMonoTests
