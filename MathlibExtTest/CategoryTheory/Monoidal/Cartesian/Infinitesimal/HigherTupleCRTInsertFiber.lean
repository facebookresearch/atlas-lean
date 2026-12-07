/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleCRTInsertFiber
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT

/-!
The original moduli 8 and 12 have a prescribed family. Two different order-two
tuples modulo 27 extend it, while agreeing with the old recombination modulo 3.
-/


noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleCRTInsertFiberTests

open HigherTupleFiniteNoncoprimeCRTTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {a b : ℕ} (h : a ∣ b) :
    IsRingHom (↾(ZMod.castHom h (ZMod a)) : ZMod b ⟶ ZMod a) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ (ZMod.castHom h (ZMod a)).map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ (ZMod.castHom h (ZMod a)).map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ (ZMod.castHom h (ZMod a)).map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ (ZMod.castHom h (ZMod a)).map_add x.1 x.2

private abbrev crtModel (q : ℕ) : CommRingObj (C := Type) (ZMod q) := inferInstance

private theorem castModel (a b : ℕ) (h : a ∣ b) :
    IsRingHom (↾(ZMod.castHom h (ZMod a)) : ZMod b ⟶ ZMod a) := inferInstance

private abbrev I := Fin 2
private def oldMod : I → ℕ := ![8, 12]
private abbrev fullMod (i : Option I) : ℕ := Option.rec 27 oldMod i
private abbrev Old := ZMod (Finset.univ.lcm oldMod)
private abbrev Full := ZMod (Finset.univ.lcm fullMod)
private abbrev Extra := ZMod 27
private theorem oldNonzero : ∀ i, oldMod i ≠ 0 := by decide
private theorem fullNonzero (i : Option I) : fullMod i ≠ 0 := by
  cases i with
  | none => decide
  | some i => exact oldNonzero i

local notation "castTuple[" a "," b "," h "]" =>
  map 2 2 (CommRingObjCat.Hom.mk (↾(ZMod.castHom h (ZMod a))) :
    CommRingObjCat.mk (ZMod b) ⟶ CommRingObjCat.mk (ZMod a))

private theorem map_read {a b : ℕ} (h : a ∣ b) (x : T ⟶ D (ZMod b)) (c : Fin 2) :
    ((x ≫ castTuple[a,b,h]) ≫ coord (ZMod a) 2 2 c) PUnit.unit =
      ZMod.castHom h (ZMod a) ((x ≫ coord (ZMod b) 2 2 c) PUnit.unit) := by
  rw [Category.assoc, map_coord, ← Category.assoc]
  rfl

private def prescribedValues : ∀ i : I, Fin 2 → ZMod (oldMod i) :=
  Fin.cases ![6, 2] (fun _ ↦ ![6, 6])
private theorem oldWords (i : I) :
    ∀ a b c, prescribedValues i a * prescribedValues i b * prescribedValues i c = 0 := by
  have h : ∀ i a b c, prescribedValues i a * prescribedValues i b * prescribedValues i c = 0 :=
    by decide
  exact h i
private theorem pairValues : ∀ i j c,
    ZMod.castHom (Nat.gcd_dvd_left (oldMod i) (oldMod j)) _ (prescribedValues i c) =
      ZMod.castHom (Nat.gcd_dvd_right (oldMod i) (oldMod j))
        (ZMod (Nat.gcd (oldMod i) (oldMod j))) (prescribedValues j c) := by decide

private def prescribed : FiniteCRTTupleFamily oldMod 2 2 T := by
  refine ⟨fun i ↦ point (prescribedValues i) (oldWords i), ?_⟩
  intro i j
  apply hom_ext (ZMod (Nat.gcd (oldMod i) (oldMod j))) 2 2
  intro c
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  rw [map_read, map_read, point_read, point_read]
  exact pairValues i j c

private abbrev oldEquiv := finiteNoncoprimeCRTTupleEquiv (T := T) oldMod 2 2 oldNonzero
private abbrev oldRecombined := oldEquiv.symm prescribed
private def oldAnswer : Fin 2 → Old := ![6, 18]
private abbrev oldResidue (i : I) : Old →+* ZMod (oldMod i) :=
  ZMod.castHom (Finset.dvd_lcm (Finset.mem_univ i)) _
private theorem oldAnswerReads : ∀ i c, oldResidue i (oldAnswer c) = prescribedValues i c :=
  by decide

private theorem old_read (c : Fin 2) :
    (oldRecombined ≫ coord Old 2 2 c) PUnit.unit = oldAnswer c := by
  let values (i : I) : ZMod (oldMod i) :=
    (prescribed.val i ≫ coord (ZMod (oldMod i)) 2 2 c) PUnit.unit
  have h : ∃ z : Old, ∀ i, oldResidue i z = values i :=
    ⟨oldAnswer c, fun i ↦ (oldAnswerReads i c).trans
      (point_read (prescribedValues i) (oldWords i) c).symm⟩
  unfold oldRecombined oldEquiv finiteNoncoprimeCRTTupleEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord]
  change h.choose = oldAnswer c
  apply finite_residue_ext oldMod oldNonzero
  intro i
  exact (h.choose_spec i).trans ((point_read (prescribedValues i) (oldWords i) c).trans
    (oldAnswerReads i c).symm)

example : (oldRecombined ≫ coord Old 2 2 0) PUnit.unit = 6 ∧
    (oldRecombined ≫ coord Old 2 2 1) PUnit.unit = 18 := by
  rw [old_read 0, old_read 1]
  decide

private abbrev insertion := finiteCRTTupleInsertFiberEquiv
  (model := crtModel) (ringCasts := castModel) oldMod 27 2 2 oldNonzero (by decide) prescribed
private abbrev restriction :=
  finiteCRTTupleFamilyRestrict fullMod Option.some crtModel castModel 2 2 (T := T)
private abbrev fullEquiv := finiteNoncoprimeCRTTupleEquiv (T := T) fullMod 2 2 fullNonzero
private def fullValues (v : Bool) : Fin 2 → Full := if v then ![30, 114] else ![30, 138]
private theorem fullWords (v : Bool) :
    ∀ a b c, fullValues v a * fullValues v b * fullValues v c = 0 := by
  have h : ∀ v a b c, fullValues v a * fullValues v b * fullValues v c = 0 := by decide
  exact h v
private abbrev fullFamily (v : Bool) := fullEquiv (point (fullValues v) (fullWords v))

private theorem full_read (v : Bool) (i : Option I) (c : Fin 2) :
    ((fullFamily v).val i ≫ coord (ZMod (fullMod i)) 2 2 c) PUnit.unit =
      ZMod.castHom (Finset.dvd_lcm (f := fullMod) (Finset.mem_univ i)) _ (fullValues v c) := by
  let h : fullMod i ∣ Finset.univ.lcm fullMod := Finset.dvd_lcm (Finset.mem_univ i)
  change ((point (fullValues v) (fullWords v) ≫ castTuple[fullMod i,Finset.univ.lcm fullMod,h]) ≫
    coord (ZMod (fullMod i)) 2 2 c) PUnit.unit = _
  rw [map_read, point_read]

private theorem restrict_read (v : Bool) (i : I) (c : Fin 2) :
    ((restriction (fullFamily v)).val i ≫ coord (ZMod (oldMod i)) 2 2 c) PUnit.unit =
      prescribedValues i c := by
  exact (full_read v (some i) c).trans (by
    have h : ∀ v i c, ZMod.castHom (Finset.dvd_lcm (f := fullMod) (Finset.mem_univ (some i))) _
        (fullValues v c) = prescribedValues i c := by decide
    exact h v i c)

private def fromFull (v : Bool) :
    {y : FiniteCRTTupleFamily fullMod 2 2 T // restriction y = prescribed} := by
  refine ⟨fullFamily v, ?_⟩
  apply Subtype.ext
  funext i
  apply hom_ext (ZMod (oldMod i)) 2 2
  intro c
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  exact (restrict_read v i c).trans (point_read (prescribedValues i) (oldWords i) c).symm

example : ((insertion (fromFull false)).val ≫ coord Extra 2 2 1) PUnit.unit = 3 ∧
    ((insertion (fromFull true)).val ≫ coord Extra 2 2 1) PUnit.unit = 6 := by
  change ((fullFamily false).val none ≫ coord Extra 2 2 1) PUnit.unit = 3 ∧
    ((fullFamily true).val none ≫ coord Extra 2 2 1) PUnit.unit = 6
  rw [full_read false none, full_read true none]
  decide

private def extraValues (v : Bool) : Fin 2 → Extra := if v then ![3, 6] else ![3, 3]
private theorem extraWords (v : Bool) :
    ∀ a b c, extraValues v a * extraValues v b * extraValues v c = 0 := by
  have h : ∀ v a b c, extraValues v a * extraValues v b * extraValues v c = 0 := by decide
  exact h v

private def extra (v : Bool) : {u : T ⟶ D Extra //
    u ≫ castTuple[Nat.gcd 27 (Finset.univ.lcm oldMod),27,Nat.gcd_dvd_left _ _] =
      oldRecombined ≫ castTuple[Nat.gcd 27 (Finset.univ.lcm oldMod),Finset.univ.lcm oldMod,
        Nat.gcd_dvd_right _ _]} := by
  refine ⟨point (extraValues v) (extraWords v), ?_⟩
  apply hom_ext (ZMod (Nat.gcd 27 (Finset.univ.lcm oldMod))) 2 2
  intro c
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  rw [map_read, map_read, point_read, old_read]
  have eq : ∀ v c, ZMod.castHom (Nat.gcd_dvd_left 27 (Finset.univ.lcm oldMod)) _
      (extraValues v c) = ZMod.castHom (Nat.gcd_dvd_right 27 (Finset.univ.lcm oldMod))
        (ZMod (Nat.gcd 27 (Finset.univ.lcm oldMod))) (oldAnswer c) := by decide
  exact eq v c

example : ((insertion.symm (extra false)).val.val none ≫ coord Extra 2 2 1) PUnit.unit = 3 ∧
    ((insertion.symm (extra true)).val.val none ≫ coord Extra 2 2 1) PUnit.unit = 6 ∧
    ((restriction (insertion.symm (extra true)).val).val 0 ≫ coord (ZMod 8) 2 2 0)
      PUnit.unit = 6 := by
  change (point (extraValues false) (extraWords false) ≫ coord Extra 2 2 1) PUnit.unit = 3 ∧
    (point (extraValues true) (extraWords true) ≫ coord Extra 2 2 1) PUnit.unit = 6 ∧
    (point (prescribedValues 0) (oldWords 0) ≫ coord (ZMod 8) 2 2 0) PUnit.unit = 6
  exact ⟨(point_read (extraValues false) (extraWords false) 1).trans (by decide),
    (point_read (extraValues true) (extraWords true) 1).trans (by decide),
    (point_read (prescribedValues 0) (oldWords 0) 0).trans (by rfl)⟩

end HigherTupleCRTInsertFiberTests
