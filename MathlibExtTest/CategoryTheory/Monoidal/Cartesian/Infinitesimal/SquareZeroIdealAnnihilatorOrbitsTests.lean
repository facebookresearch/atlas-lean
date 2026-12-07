/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIdealAnnihilatorOrbits
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIdealAnnihilatorAction
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAnnihilatorTranslation
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.RingTheory.DualNumber

/-!
In a product of two integer dual rings, the ideal moves only the nilpotent
coordinate in the first factor. The second factor detects distinct orbits.
-/

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj CommRingObj RingObj DualNumber

noncomputable section

namespace SquareZeroIdealAnnihilatorOrbitsTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Dual := DualNumber ℤ
private abbrev R := Dual × Dual
private abbrev D := firstOrderInfinitesimals R

private def axes (m n : ℤ) : Unit ⟶ R := ↾fun _ ↦
  (TrivSqZeroExt.inr m, TrivSqZeroExt.inr n)

private def reduceFirst : (Unit ⟶ R) →+* (ℤ × Dual) where
  toFun f := ((f ()).1.fst, (f ()).2)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev I : Ideal (Unit ⟶ R) := RingHom.ker reduceFirst

private theorem ideal_coord {f : Unit ⟶ R} (hf : f ∈ I) :
    f () = (TrivSqZeroExt.inr (f ()).1.snd, 0) := by
  have he := RingHom.mem_ker.mp hf
  have hfirst : (f ()).1.fst = 0 := congrArg Prod.fst he
  have hsecond : (f ()).2 = 0 := congrArg Prod.snd he
  exact Prod.ext ((TrivSqZeroExt.mem_kerIdeal_iff_inr ℤ ℤ _).mp hfirst) hsecond

private theorem squareZero : I * I = ⊥ := by
  apply le_antisymm _ bot_le
  apply Ideal.mul_le.mpr
  intro f hf g hg
  apply Ideal.mem_bot.mpr
  apply ConcreteCategory.hom_ext
  intro p
  cases p
  change f () * g () = 0
  rw [ideal_coord hf, ideal_coord hg]
  exact Prod.ext (TrivSqZeroExt.inr_mul_inr _ _ _) (zero_mul _)

private abbrev Fibre := idealAnnihilatorFibre R I squareZero
local instance : AddAction I Fibre := idealAnnihilatorAddAction R I squareZero

private def diskAxes (m n : ℤ) : Unit ⟶ D :=
  firstOrderInfinitesimals.lift (axes m n) (by
    apply ConcreteCategory.hom_ext
    intro p
    exact Prod.ext (TrivSqZeroExt.inr_mul_inr _ _ _) (TrivSqZeroExt.inr_mul_inr _ _ _))

private theorem diskAxes_coord (m n : ℤ) : diskAxes m n ≫ ι R = axes m n :=
  firstOrderInfinitesimals.lift_ι _ _

private def point (m n : ℤ) : Fibre :=
  ⟨diskAxes m n, (idealAnnihilator_condition R I squareZero _).2 (by
    intro f
    rw [diskAxes_coord]
    apply ConcreteCategory.hom_ext
    intro p
    cases p
    change axes m n () * f.val () = 0
    rw [ideal_coord f.property]
    exact Prod.ext (TrivSqZeroExt.inr_mul_inr _ _ _) (mul_zero _))⟩

private def offset : I := ⟨axes 3 0, RingHom.mem_ker.mpr rfl⟩
private abbrev x := point 1 2
private abbrev y := point 4 2
private abbrev z := point 4 5

/-- Applying the fixed-point translation adds to the first axis and leaves the second alone. -/
private theorem direct_translate : (offset +ᵥ x).val ≫ ι R = axes 4 2 := by
  have hc : (offset +ᵥ x).val ≫ ι R = x.val ≫ ι R + (offset : Unit ⟶ R) := by
    change (idealAnnihilatorTranslate R I squareZero offset x).val ≫ ι R = _
    simp only [idealAnnihilatorTranslate, translateInFixedFibre, annihilatorTranslate,
      firstOrderInfinitesimals.shift, idealDiskPoint, firstOrderInfinitesimals.lift_ι]
    exact firstOrderInfinitesimals.lift_ι _
      (square_add R (comp_ι_mul_comp_ι R x.val) (ideal_mul_eq_zero R squareZero offset offset)
        ((idealAnnihilator_condition R I squareZero x.val).1 x.property offset))
  rw [hc, show x.val = diskAxes 1 2 from rfl, diskAxes_coord]
  rfl

example : x ≠ y := by
  intro h
  have hv := congrArg (fun p : Fibre ↦ ((p.val ≫ ι R) ()).1.snd) h
  change ((diskAxes 1 2 ≫ ι R) ()).1.snd = ((diskAxes 4 2 ≫ ι R) ()).1.snd at hv
  rw [diskAxes_coord, diskAxes_coord] at hv
  change (1 : ℤ) = 4 at hv
  omega

/-- The actual native orbit relation identifies the two points using the explicit offset. -/
example : (⟦y⟧ : AddAction.orbitRel.Quotient I Fibre) = ⟦x⟧ := by
  apply Quotient.sound
  refine ⟨offset, ?_⟩
  apply Subtype.ext
  apply firstOrderInfinitesimals.hom_ext
  exact direct_translate.trans (diskAxes_coord 4 2).symm

private def quotientRead : ((Unit ⟶ R) ⧸ I) →+* (ℤ × Dual) :=
  Ideal.Quotient.lift I reduceFirst (fun _ h ↦ RingHom.mem_ker.mp h)

private theorem quotientRead_orbit (m n : ℤ) :
    quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦point m n⟧) =
      (0, TrivSqZeroExt.inr n) := by
  rw [idealAnnihilatorOrbitEmbedding_mk, quotientRead, Ideal.Quotient.lift_mk]
  change reduceFirst (diskAxes m n ≫ ι R) = _
  rw [diskAxes_coord]
  rfl

/-- Evaluating the literal quotient map distinguishes the second coordinate independently. -/
example : (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦x⟧)).2.snd = 2 ∧
    (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦y⟧)).2.snd = 2 ∧
    (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦z⟧)).2.snd = 5 := by
  rw [quotientRead_orbit, quotientRead_orbit, quotientRead_orbit]
  exact ⟨rfl, rfl, rfl⟩

example : (⟦z⟧ : AddAction.orbitRel.Quotient I Fibre) ≠ ⟦x⟧ := by
  intro h
  have hv := congrArg (fun q : AddAction.orbitRel.Quotient I Fibre ↦
    (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero q)).2.snd) h
  change (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦z⟧)).2.snd =
    (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦x⟧)).2.snd at hv
  rw [quotientRead_orbit, quotientRead_orbit] at hv
  change (5 : ℤ) = 2 at hv
  omega

example : Ideal.Quotient.mk I (1 : Unit ⟶ R) ∉
    Set.range (idealAnnihilatorOrbitEmbedding R I squareZero) := by
  intro h
  have hsq := ((idealAnnihilatorOrbitEmbedding_mk_mem_range R I squareZero 1).mp h).1
  have hv := congrArg (fun f : Unit ⟶ R ↦ (f ()).2.fst) hsq
  change (1 : ℤ) = 0 at hv
  exact one_ne_zero hv

private theorem quotientRead_embedding_direct (p : Fibre) :
    quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦p⟧) =
      reduceFirst (p.val ≫ ι R) := by
  unfold idealAnnihilatorOrbitEmbedding
  change quotientRead (Ideal.Quotient.mk I (p.val ≫ ι R)) = _
  rw [quotientRead, Ideal.Quotient.lift_mk]

private theorem quotientRead_point_direct (m n : ℤ) :
    quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦point m n⟧) =
      (0, TrivSqZeroExt.inr n) := by
  rw [quotientRead_embedding_direct]
  change reduceFirst (diskAxes m n ≫ ι R) = _
  rw [diskAxes_coord]
  rfl

/-- Read the three orbit generators by reducing the native quotient lift. -/
example : (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦x⟧)).2.snd = 2 ∧
    (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦y⟧)).2.snd = 2 ∧
    (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦z⟧)).2.snd = 5 := by
  rw [quotientRead_point_direct, quotientRead_point_direct, quotientRead_point_direct]
  exact ⟨rfl, rfl, rfl⟩

/-- The unit residue would force scalar coordinate `1` in the untouched second factor. -/
example : Ideal.Quotient.mk I (1 : Unit ⟶ R) ∉
    Set.range (idealAnnihilatorOrbitEmbedding R I squareZero) := by
  rintro ⟨q, hq⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  have hread := congrArg (fun r : (Unit ⟶ R) ⧸ I ↦ (quotientRead r).2.fst) hq
  change (quotientRead (idealAnnihilatorOrbitEmbedding R I squareZero ⟦p⟧)).2.fst =
    (quotientRead (Ideal.Quotient.mk I (1 : Unit ⟶ R))).2.fst at hread
  rw [quotientRead_embedding_direct, quotientRead, Ideal.Quotient.lift_mk] at hread
  change ((p.val ≫ ι R) ()).2.fst = (1 : ℤ) at hread
  have hsq := congrArg (fun f : Unit ⟶ R ↦ (f ()).2.fst) (comp_ι_mul_comp_ι R p.val)
  change ((p.val ≫ ι R) ()).2.fst * ((p.val ≫ ι R) ()).2.fst = (0 : ℤ) at hsq
  rw [hread, one_mul] at hsq
  exact one_ne_zero hsq

#print axioms idealAnnihilator_isCancelVAdd
#print axioms idealAnnihilator_orbitRel_iff
#print axioms idealAnnihilatorOrbitEmbedding
#print axioms idealAnnihilatorOrbitEmbedding_mk_mem_range

end SquareZeroIdealAnnihilatorOrbitsTests
