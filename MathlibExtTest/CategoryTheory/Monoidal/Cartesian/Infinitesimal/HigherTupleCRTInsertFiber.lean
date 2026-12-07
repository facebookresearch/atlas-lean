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

private theorem insertedOldRead (v : Bool) (i : I) (c : Fin 2) :
    (((restriction (insertion.symm (extra v)).val).val i) ≫
      coord (ZMod (oldMod i)) 2 2 c) PUnit.unit = prescribedValues i c := by
  change (point (prescribedValues i) (oldWords i) ≫ coord (ZMod (oldMod i)) 2 2 c)
    PUnit.unit = _
  exact point_read (prescribedValues i) (oldWords i) c

/-- Each positive insertion retains all four original coordinates. -/
example (v : Bool) :
    (((restriction (insertion.symm (extra v)).val).val 0) ≫ coord (ZMod (oldMod 0)) 2 2 0)
      PUnit.unit = 6 ∧
    (((restriction (insertion.symm (extra v)).val).val 0) ≫ coord (ZMod (oldMod 0)) 2 2 1)
      PUnit.unit = 2 ∧
    (((restriction (insertion.symm (extra v)).val).val 1) ≫ coord (ZMod (oldMod 1)) 2 2 0)
      PUnit.unit = 6 ∧
    (((restriction (insertion.symm (extra v)).val).val 1) ≫ coord (ZMod (oldMod 1)) 2 2 1)
      PUnit.unit = 6 :=
  ⟨(insertedOldRead v 0 0).trans (by rfl), (insertedOldRead v 0 1).trans (by rfl),
    (insertedOldRead v 1 0).trans (by rfl), (insertedOldRead v 1 1).trans (by rfl)⟩

private def blockedMod : I → ℕ := ![8, 18]
private abbrev BlockedLcm := Finset.univ.lcm blockedMod
private abbrev BlockedOld := ZMod BlockedLcm
private abbrev blockedFullMod (i : Option I) : ℕ := Option.rec 27 blockedMod i
private abbrev blockedRestrict :=
  finiteCRTTupleFamilyRestrict blockedFullMod Option.some crtModel castModel 2 2 (T := T)
private theorem blockedNonzero : ∀ i, blockedMod i ≠ 0 := by decide
private def blockedValues : ∀ i : I, Fin 2 → ZMod (blockedMod i) :=
  Fin.cases ![6, 0] (fun _ ↦ ![6, 0])
private theorem blockedWords (i : I) :
    ∀ a b c, blockedValues i a * blockedValues i b * blockedValues i c = 0 := by
  have h : ∀ i a b c, blockedValues i a * blockedValues i b * blockedValues i c = 0 :=
    by decide
  exact h i
private theorem blockedPairValues : ∀ i j c,
    ZMod.castHom (Nat.gcd_dvd_left (blockedMod i) (blockedMod j))
      (ZMod (Nat.gcd (blockedMod i) (blockedMod j))) (blockedValues i c) =
    ZMod.castHom (Nat.gcd_dvd_right (blockedMod i) (blockedMod j))
      (ZMod (Nat.gcd (blockedMod i) (blockedMod j))) (blockedValues j c) := by decide

private def blockedPrescribed : FiniteCRTTupleFamily blockedMod 2 2 T := by
  refine ⟨fun i ↦ point (blockedValues i) (blockedWords i), ?_⟩
  intro i j
  apply hom_ext (ZMod (Nat.gcd (blockedMod i) (blockedMod j))) 2 2
  intro c
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  rw [map_read, map_read, point_read, point_read]
  exact blockedPairValues i j c

private abbrev blockedEquiv := finiteNoncoprimeCRTTupleEquiv
  (T := T) blockedMod 2 2 blockedNonzero
private abbrev blockedRecombined := blockedEquiv.symm blockedPrescribed
private def blockedAnswer : Fin 2 → BlockedOld := ![6, 0]
private abbrev blockedResidue (i : I) : BlockedOld →+* ZMod (blockedMod i) :=
  ZMod.castHom (Finset.dvd_lcm (Finset.mem_univ i)) _
private theorem blockedAnswerReads : ∀ i c,
    blockedResidue i (blockedAnswer c) = blockedValues i c := by decide

private theorem blockedRecombinedRead (c : Fin 2) :
    (blockedRecombined ≫ coord BlockedOld 2 2 c) PUnit.unit = blockedAnswer c := by
  let values (i : I) : ZMod (blockedMod i) :=
    (blockedPrescribed.val i ≫ coord (ZMod (blockedMod i)) 2 2 c) PUnit.unit
  have h : ∃ z : BlockedOld, ∀ i, blockedResidue i z = values i :=
    ⟨blockedAnswer c, fun i ↦ (blockedAnswerReads i c).trans
      (point_read (blockedValues i) (blockedWords i) c).symm⟩
  unfold blockedRecombined blockedEquiv finiteNoncoprimeCRTTupleEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord]
  change h.choose = blockedAnswer c
  apply finite_residue_ext blockedMod blockedNonzero
  intro i
  exact (h.choose_spec i).trans ((point_read (blockedValues i) (blockedWords i) c).trans
    (blockedAnswerReads i c).symm)

example : BlockedLcm = 72 ∧ Nat.gcd 27 BlockedLcm = 9 ∧
    (blockedRecombined ≫ coord BlockedOld 2 2 0) PUnit.unit = 6 ∧
    (blockedRecombined ≫ coord BlockedOld 2 2 1) PUnit.unit = 0 :=
  ⟨by decide, by decide, (blockedRecombinedRead 0).trans (by decide),
    (blockedRecombinedRead 1).trans (by decide)⟩

private def blockedExtraValues : Fin 2 → Extra := ![3, 0]
private theorem blockedExtraWords :
    ∀ a b c, blockedExtraValues a * blockedExtraValues b * blockedExtraValues c = 0 := by decide
private abbrev blockedExtra := point blockedExtraValues blockedExtraWords

private theorem dvdBlockedLcm : 9 ∣ BlockedLcm := by decide
private theorem dvdBlocked18 : 9 ∣ blockedMod 1 := by decide
private theorem dvdBlocked27 : 9 ∣ 27 := by decide

/-- The literal overlap maps read different values on two admissible tuples. -/
example :
    ((blockedRecombined ≫ castTuple[9,BlockedLcm,dvdBlockedLcm]) ≫ coord (ZMod 9) 2 2 0)
      PUnit.unit = 6 ∧
    ((blockedExtra ≫ castTuple[9,27,dvdBlocked27]) ≫ coord (ZMod 9) 2 2 0) PUnit.unit = 3 := by
  rw [map_read, map_read, blockedRecombinedRead, point_read]
  decide

/-- An extending family would already have to agree on the old 18–new 27 pair. -/
example : ¬∃ y : FiniteCRTTupleFamily blockedFullMod 2 2 T,
    blockedRestrict y = blockedPrescribed ∧ y.val none = blockedExtra := by
  rintro ⟨y, hy, he⟩
  have read18 : y.val (some 1) = blockedPrescribed.val 1 :=
    congrArg (fun w : FiniteCRTTupleFamily blockedMod 2 2 T ↦ w.val 1) hy
  have h := y.property (some 1) none
  change y.val (some 1) ≫ castTuple[9,blockedMod 1,dvdBlocked18] =
    y.val none ≫ castTuple[9,27,dvdBlocked27] at h
  rw [read18, he] at h
  have mismatch := ConcreteCategory.congr_hom
    (congrArg (fun w : T ⟶ D (ZMod 9) ↦ w ≫ coord (ZMod 9) 2 2 0) h) PUnit.unit
  change ((point (blockedValues 1) (blockedWords 1) ≫
      castTuple[9,blockedMod 1,dvdBlocked18]) ≫ coord (ZMod 9) 2 2 0) PUnit.unit =
    ((blockedExtra ≫ castTuple[9,27,dvdBlocked27]) ≫ coord (ZMod 9) 2 2 0) PUnit.unit at mismatch
  rw [map_read, map_read, point_read, point_read] at mismatch
  exact (by decide :
    ZMod.castHom (by decide : 9 ∣ blockedMod 1) (ZMod 9) (blockedValues 1 0) ≠
      ZMod.castHom (by decide : 9 ∣ 27) (ZMod 9) (blockedExtraValues 0)) mismatch

end HigherTupleCRTInsertFiberTests
