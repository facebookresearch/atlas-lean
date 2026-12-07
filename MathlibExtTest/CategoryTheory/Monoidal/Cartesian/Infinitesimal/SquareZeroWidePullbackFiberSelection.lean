/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiberSelection
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-! A fixed-base map repeats the factor modulo 36 with two different maps, uses the
factor modulo 100 once, and omits the factor modulo 4. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWidePullbackFiberSelectionTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev B := ZMod 4
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [Ring A] := firstOrderInfinitesimals A
private abbrev I := Option Bool

private def internal {A A' : Type} [Ring A] [Ring A'] (f : A →+* A') :
    RingObjCat.mk A ⟶ RingObjCat.mk A' where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2) }

section Model

variable {L : Type} {A : L → Type} [∀ j, Ring (A j)] (f : ∀ j, A j →+* B)

private def compatibleRing : Subring (B × (∀ j, A j)) where
  carrier := {x | ∀ j, f j (x.2 j) = x.1}
  zero_mem' j := (f j).map_zero
  one_mem' j := (f j).map_one
  add_mem' {x y} hx hy j := by
    change f j (x.2 j + y.2 j) = x.1 + y.1
    rw [map_add, hx j, hy j]
  mul_mem' {x y} hx hy j := by
    change f j (x.2 j * y.2 j) = x.1 * y.1
    rw [map_mul, hx j, hy j]
  neg_mem' {x} hx j := by
    change f j (-x.2 j) = -x.1
    rw [map_neg, hx j]

private abbrev P := ↥(compatibleRing f)
private abbrev base := (RingHom.fst B (∀ j, A j)).comp (compatibleRing f).subtype
private def factor (j : L) : P f →+* A j where
  toFun x := x.val.2 j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev b := internal (base f)
private abbrev p (j : L) := internal (factor f j)
private abbrev a (j : L) := internal (f j)
private theorem compatible (j : L) : (p f j).hom ≫ (a f j).hom = (b f).hom :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property j

private def carrierLimit : IsLimit
    (WidePullbackCone.mk (b f).hom (fun j ↦ (p f j).hom) (compatible f)) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ ⟨(s.base x, fun j ↦ s.π j x),
    fun j ↦ congrArg (fun k : s.pt ⟶ B ↦ k x) (s.condition j)⟩) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) hb)
      (funext fun j ↦ congrArg (fun k : s.pt ⟶ A j ↦ k x) (hp j))

end Model

private abbrev A : I → Type
  | none => B
  | some false => ZMod 36
  | some true => ZMod 100
private abbrev F : I → Type
  | none => ZMod 12
  | some false => ZMod 20
  | some true => ZMod 36
private instance (i : I) : Ring (A i) := by
  cases i with
  | none => exact inferInstanceAs (Ring B)
  | some i => cases i
              · exact inferInstanceAs (Ring (ZMod 36))
              · exact inferInstanceAs (Ring (ZMod 100))
private instance (j : I) : Ring (F j) := by
  cases j with
  | none => exact inferInstanceAs (Ring (ZMod 12))
  | some j => cases j
              · exact inferInstanceAs (Ring (ZMod 20))
              · exact inferInstanceAs (Ring (ZMod 36))

private def reduceA (i : I) : A i →+* B := by
  cases i with
  | none => exact RingHom.id B
  | some i => cases i
              · exact ZMod.castHom (by decide : 4 ∣ 36) B
              · exact ZMod.castHom (by decide : 4 ∣ 100) B
private def reduceF (j : I) : F j →+* B := by
  cases j with
  | none => exact ZMod.castHom (by decide : 4 ∣ 12) B
  | some j => cases j
              · exact ZMod.castHom (by decide : 4 ∣ 20) B
              · exact ZMod.castHom (by decide : 4 ∣ 36) B

private abbrev select : I → I
  | none => some false
  | some false => some true
  | some true => some false
private def factorMap (j : I) : A (select j) →+* F j := by
  cases j with
  | none => exact ZMod.castHom (by decide : 12 ∣ 36) (ZMod 12)
  | some j => cases j
              · exact ZMod.castHom (by decide : 20 ∣ 100) (ZMod 20)
              · exact RingHom.id (ZMod 36)
private theorem commutes (j : I) : ∀ v : A (select j),
    reduceF j (factorMap j v) = reduceA (select j) v := by
  cases j with
  | none => decide
  | some j => cases j <;> decide

private def carrierMap : P reduceA →+* P reduceF where
  toFun x := ⟨(x.val.1, fun j ↦ factorMap j (x.val.2 (select j))),
    fun j ↦ (commutes j _).trans (x.property (select j))⟩
  map_zero' := Subtype.ext (Prod.ext rfl (funext fun j ↦ (factorMap j).map_zero))
  map_one' := Subtype.ext (Prod.ext rfl (funext fun j ↦ (factorMap j).map_one))
  map_add' _ _ := Subtype.ext (Prod.ext rfl (funext fun j ↦ (factorMap j).map_add _ _))
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (funext fun j ↦ (factorMap j).map_mul _ _))

private abbrev m := internal carrierMap
private abbrev k (j : I) := internal (factorMap j)
private theorem mBase : m ≫ b reduceF = b reduceA := RingObjCat.hom_ext rfl
private theorem mLeg (j : I) : m ≫ p reduceF j = p reduceA (select j) ≫ k j :=
  RingObjCat.hom_ext rfl
private theorem kBase (j : I) : k j ≫ a reduceF j = a reduceA (select j) := by
  apply RingObjCat.hom_ext
  exact ConcreteCategory.hom_ext _ _ (commutes j)

example : m.hom = WidePullbackCone.IsLimit.lift (carrierLimit reduceF) (b reduceA).hom
    (fun j ↦ (p reduceA (select j) ≫ k j).hom)
    (fun j ↦ by
      change (p reduceA (select j)).hom ≫ (k j).hom ≫ (a reduceF j).hom = _
      rw [show (k j).hom ≫ (a reduceF j).hom = (a reduceA (select j)).hom from
        congrArg RingObjCat.Hom.hom (kBase j), compatible]) := rfl

private def point {A : Type} [Ring A] (x : A) (hx : x * x = 0) : T ⟶ D A :=
  lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ fun _ ↦ hx)
@[reassoc]
private theorem pointRead {A : Type} [Ring A] (x : A) (hx : x * x = 0) :
    point x hx ≫ ι A = ↾fun _ ↦ x := by unfold point; rw [lift_ι]
private def basePoint : T ⟶ D B := point 2 (by decide)

private def entries (i : I) : A i := by
  cases i with
  | none => exact 2
  | some i => cases i
              · exact 30
              · exact 90
private theorem entriesBase (i : I) : reduceA i (entries i) = 2 := by
  cases i with
  | none => decide
  | some i => cases i <;> decide
private theorem entriesSq (i : I) : entries i * entries i = 0 := by
  cases i with
  | none => decide
  | some i => cases i <;> decide

private def sample : P reduceA := ⟨(2, entries), entriesBase⟩
private theorem sampleSq : sample * sample = 0 :=
  Subtype.ext (Prod.ext (by decide : (2 : B) * 2 = 0) (funext entriesSq))
private def sourcePoint : {x : T ⟶ D (P reduceA) // x ≫ map (b reduceA).hom = basePoint} :=
  ⟨point sample sampleSq, by
    apply firstOrderInfinitesimals.hom_ext
    rw [Category.assoc, map_ι, ← Category.assoc, pointRead, basePoint, pointRead]
    rfl⟩

private abbrev src := diskWidePullbackFiberEquiv (compatible reduceA) (carrierLimit reduceA)
  basePoint
private abbrev dst := diskWidePullbackFiberEquiv (compatible reduceF) (carrierLimit reduceF)
  basePoint

private theorem leftRead (j : I) :
    ((dst (diskFiberMap m mBase sourcePoint) j).val ≫ ι (F j)) PUnit.unit =
      factorMap j (entries (select j)) := by
  change (point sample sampleSq ≫ map m.hom ≫
    (diskWidePullbackIso (compatible reduceF) (carrierLimit reduceF)).hom ≫
      WidePullback.π (fun j ↦ map (a reduceF j).hom) j ≫ ι (F j)) PUnit.unit = _
  rw [diskWidePullbackIso_hom_π_assoc, map_ι, map_ι_assoc, pointRead_assoc]
  rfl

private theorem rightRead (j : I) :
    ((diskFiberMap (k j) (kBase j) (src sourcePoint (select j))).val ≫
      ι (F j)) PUnit.unit = factorMap j (entries (select j)) := by
  change (((point sample sampleSq ≫
    (diskWidePullbackIso (compatible reduceA) (carrierLimit reduceA)).hom ≫
      WidePullback.π (fun i ↦ map (a reduceA i).hom) (select j)) ≫ map (k j).hom) ≫
        ι (F j)) PUnit.unit = _
  simp only [Category.assoc, diskWidePullbackIso_hom_π_assoc, map_ι, map_ι_assoc]
  rw [pointRead_assoc]
  rfl

example : ((dst (diskFiberMap m mBase sourcePoint) none).val ≫ ι (F none)) PUnit.unit =
      (6 : ZMod 12) ∧
    ((dst (diskFiberMap m mBase sourcePoint) (some false)).val ≫
      ι (F (some false))) PUnit.unit = (10 : ZMod 20) ∧
    ((dst (diskFiberMap m mBase sourcePoint) (some true)).val ≫
      ι (F (some true))) PUnit.unit = (30 : ZMod 36) :=
  ⟨leftRead none, leftRead (some false), leftRead (some true)⟩

example : ((diskFiberMap (k none) (kBase none) (src sourcePoint (select none))).val ≫
      ι (F none)) PUnit.unit = (6 : ZMod 12) ∧
    ((diskFiberMap (k (some false)) (kBase (some false))
      (src sourcePoint (select (some false)))).val ≫ ι (F (some false))) PUnit.unit =
        (10 : ZMod 20) ∧
    ((diskFiberMap (k (some true)) (kBase (some true))
      (src sourcePoint (select (some true)))).val ≫ ι (F (some true))) PUnit.unit =
        (30 : ZMod 36) :=
  ⟨rightRead none, rightRead (some false), rightRead (some true)⟩

private abbrev emptyReduction (_ : Fin 0) := ZMod.castHom (by decide : 4 ∣ 36) B
private def emptyMap : P reduceA →+* P emptyReduction where
  toFun x := ⟨(x.val.1, fun j ↦ j.elim0), fun j ↦ j.elim0⟩
  map_zero' := Subtype.ext (Prod.ext rfl (funext fun j ↦ j.elim0))
  map_one' := Subtype.ext (Prod.ext rfl (funext fun j ↦ j.elim0))
  map_add' _ _ := Subtype.ext (Prod.ext rfl (funext fun j ↦ j.elim0))
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (funext fun j ↦ j.elim0))
private theorem emptyBase : internal emptyMap ≫ b emptyReduction = b reduceA :=
  RingObjCat.hom_ext rfl

example : ((diskFiberMap (internal emptyMap) emptyBase sourcePoint).val ≫
    ι (P emptyReduction) ≫ (b emptyReduction).hom) PUnit.unit = 2 := by
  change (point sample sampleSq ≫ map (internal emptyMap).hom ≫
    ι (P emptyReduction) ≫ (b emptyReduction).hom) PUnit.unit = 2
  rw [map_ι_assoc, pointRead_assoc]
  rfl

private abbrev emptyDst := diskWidePullbackFiberEquiv (compatible emptyReduction)
  (carrierLimit emptyReduction) basePoint
private def emptyFamily (j : Fin 0) :
    {x : T ⟶ D (ZMod 36) // x ≫ map (a emptyReduction j).hom = basePoint} := isEmptyElim j

example : ((emptyDst.symm emptyFamily).val ≫ ι (P emptyReduction) ≫
    (b emptyReduction).hom) PUnit.unit = 2 := by
  let native := WidePullback.lift basePoint (fun j ↦ (emptyFamily j).val)
    (fun j ↦ (emptyFamily j).property)
  change ((native ≫ (diskWidePullbackIso (compatible emptyReduction)
    (carrierLimit emptyReduction)).inv) ≫ ι (P emptyReduction) ≫
      (b emptyReduction).hom) PUnit.unit = 2
  rw [Category.assoc, diskWidePullbackIso_inv_base]
  have h : native ≫ WidePullback.base (fun j ↦ map (a emptyReduction j).hom) = basePoint :=
    WidePullback.lift_base _ _ _ _
  rw [← Category.assoc, h, basePoint, pointRead]
  rfl

example : dst (diskFiberMap m mBase sourcePoint) =
    fun j ↦ diskFiberMap (k j) (kBase j) (src sourcePoint (select j)) :=
  diskWidePullbackFiberEquiv_selectedMap (compatible reduceA) (compatible reduceF)
    (carrierLimit reduceA) (carrierLimit reduceF) select k kBase m mBase mLeg basePoint sourcePoint

private def sourceFamily (i : I) :
    {x : T ⟶ D (A i) // x ≫ map (a reduceA i).hom = basePoint} :=
  ⟨point (entries i) (entriesSq i), by
    apply firstOrderInfinitesimals.hom_ext
    rw [Category.assoc, map_ι, ← Category.assoc, pointRead, basePoint, pointRead]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ entriesBase i)⟩

private def selectedFamily (j : I) :=
  diskFiberMap (k j) (kBase j) (sourceFamily (select j))

private abbrev srcIso := diskWidePullbackIso (compatible reduceA) (carrierLimit reduceA)
private abbrev dstIso := diskWidePullbackIso (compatible reduceF) (carrierLimit reduceF)
private def sourceLift := WidePullback.lift basePoint (fun i ↦ (sourceFamily i).val)
  (fun i ↦ (sourceFamily i).property)
private def selectedLift := WidePullback.lift basePoint (fun j ↦ (selectedFamily j).val)
  (fun j ↦ (selectedFamily j).property)

private theorem reconstructSelected (j : I) :
    ((dst.symm selectedFamily).val ≫ ι (P reduceF) ≫ (p reduceF j).hom) PUnit.unit =
      factorMap j (entries (select j)) := by
  change ((selectedLift ≫ dstIso.inv) ≫ ι (P reduceF) ≫ (p reduceF j).hom) PUnit.unit = _
  rw [Category.assoc, diskWidePullbackIso_inv_π, selectedLift, WidePullback.lift_π_assoc]
  change ((point (entries (select j)) (entriesSq (select j)) ≫ map (k j).hom) ≫
    ι (F j)) PUnit.unit = _
  rw [Category.assoc, map_ι, pointRead_assoc]
  rfl

private theorem transportReconstructed (j : I) :
    ((diskFiberMap m mBase (src.symm sourceFamily)).val ≫
      ι (P reduceF) ≫ (p reduceF j).hom) PUnit.unit = factorMap j (entries (select j)) := by
  have h : m.hom ≫ (p reduceF j).hom = (p reduceA (select j)).hom ≫ (k j).hom :=
    congrArg RingObjCat.Hom.hom (mLeg j)
  change (((sourceLift ≫ srcIso.inv) ≫ map m.hom) ≫ ι (P reduceF) ≫
    (p reduceF j).hom) PUnit.unit = _
  simp only [Category.assoc, map_ι_assoc, h]
  rw [diskWidePullbackIso_inv_π_assoc, sourceLift, WidePullback.lift_π_assoc]
  change (point (entries (select j)) (entriesSq (select j)) ≫
    ι (A (select j)) ≫ (k j).hom) PUnit.unit = _
  rw [pointRead_assoc]
  rfl

example : ((dst.symm selectedFamily).val ≫ ι (P reduceF) ≫
    (p reduceF (some true)).hom) PUnit.unit = (30 : ZMod 36) := reconstructSelected (some true)
example : ((diskFiberMap m mBase (src.symm sourceFamily)).val ≫ ι (P reduceF) ≫
    (p reduceF (some true)).hom) PUnit.unit = (30 : ZMod 36) := transportReconstructed (some true)

example : dst.symm selectedFamily = diskFiberMap m mBase (src.symm sourceFamily) :=
  diskWidePullbackFiberEquiv_symm_selectedMap (compatible reduceA) (compatible reduceF)
    (carrierLimit reduceA) (carrierLimit reduceF) select k kBase m mBase mLeg basePoint
      sourceFamily

end SquareZeroWidePullbackFiberSelectionTest
