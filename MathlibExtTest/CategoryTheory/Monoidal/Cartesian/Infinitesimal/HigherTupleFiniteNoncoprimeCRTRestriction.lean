/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRTRestriction
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteNoncoprimeCRT

/-!
Restrict the moduli `8, 12, 27` to the positions with moduli `8, 12, 8`.
The common multiple decreases from `216` to `24`. Both original inverses
and the literal divisor reduction can be evaluated on the compatible inputs.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleFiniteNoncoprimeCRTRestrictionTests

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

private def take : J → J := ![0, 1, 0]
private abbrev kept := moduli ∘ take
private abbrev LS := ZMod (Finset.univ.lcm kept)
private theorem kept_nonzero (j : J) : kept j ≠ 0 := nonzero (take j)
private abbrev smallComparison := finiteNoncoprimeCRTTupleEquiv (T := T) kept 2 2 kept_nonzero
private abbrev restricted :=
  finiteCRTTupleFamilyRestrict moduli take crtModel castModel 2 2 supplied
private theorem smallDiv : Finset.univ.lcm kept ∣ Finset.univ.lcm moduli :=
  Finset.lcm_dvd fun j _ ↦ Finset.dvd_lcm (f := moduli) (Finset.mem_univ (take j))
private abbrev smallCast : L →+* LS := ZMod.castHom smallDiv LS
private abbrev smallRingMap : CommRingObjCat.mk L ⟶ CommRingObjCat.mk LS :=
  CommRingObjCat.Hom.mk (↾smallCast)

example : Finset.univ.lcm kept = 24 ∧ Finset.univ.lcm moduli = 216 ∧ take 0 = take 2 := by
  decide

private def lowAnswer : Fin 2 → LS := ![18, 6]
private abbrev lowResidue (j : J) : LS →+* ZMod (kept j) :=
  ZMod.castHom (Finset.dvd_lcm (Finset.mem_univ j)) _
private theorem lowResidue_read : ∀ j c, lowResidue j (lowAnswer c) = inputs (take j) c := by
  decide

private theorem reduced_full (c : Fin 2) :
    ((e.symm supplied ≫ map 2 2 smallRingMap) ≫ coord LS 2 2 c) PUnit.unit =
      smallCast (answer c) := by
  rw [Category.assoc, map_coord 2 2 smallRingMap, ← Category.assoc]
  change smallCast ((e.symm supplied ≫ coord L 2 2 c) PUnit.unit) = _
  rw [inverse_read]

private theorem low_inverse (c : Fin 2) :
    (smallComparison.symm restricted ≫ coord LS 2 2 c) PUnit.unit = lowAnswer c := by
  let residues (j : J) : ZMod (kept j) :=
    (restricted.val j ≫ coord (ZMod (kept j)) 2 2 c) PUnit.unit
  have read (j : J) : residues j = inputs (take j) c :=
    point_read (inputs (take j)) (inputWords (take j)) c
  have compat (i j : J) : gcdLeft (take i) (take j) (residues i) =
      gcdRight (take i) (take j) (residues j) := by
    rw [read i, read j]
    exact castsAgree (take i) (take j) c
  have hx := exists_residue kept kept_nonzero residues compat
  unfold smallComparison finiteNoncoprimeCRTTupleEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord]
  change hx.choose = lowAnswer c
  apply finite_residue_ext kept kept_nonzero
  intro j
  exact (hx.choose_spec j).trans ((read j).trans (lowResidue_read j c).symm)

example : ((e.symm supplied ≫ map 2 2 smallRingMap) ≫ coord LS 2 2 0) PUnit.unit = 18 ∧
    ((e.symm supplied ≫ map 2 2 smallRingMap) ≫ coord LS 2 2 1) PUnit.unit = 6 := by
  rw [reduced_full 0, reduced_full 1]
  decide

example : (smallComparison.symm restricted ≫ coord LS 2 2 0) PUnit.unit = 18 ∧
    (smallComparison.symm restricted ≫ coord LS 2 2 1) PUnit.unit = 6 := by
  rw [low_inverse 0, low_inverse 1]
  decide

private theorem family_read (j : J) (c : Fin 2) :
    (restricted.val j ≫ coord (ZMod (kept j)) 2 2 c) PUnit.unit = inputs (take j) c :=
  point_read (inputs (take j)) (inputWords (take j)) c

example : (restricted.val 0 ≫ coord (ZMod (kept 0)) 2 2 0) PUnit.unit = 2 ∧
    (restricted.val 1 ≫ coord (ZMod (kept 1)) 2 2 0) PUnit.unit = 6 ∧
    (restricted.val 2 ≫ coord (ZMod (kept 2)) 2 2 1) PUnit.unit = 6 := by
  rw [family_read 0 0, family_read 1 0, family_read 2 1]
  decide

example : smallComparison.symm restricted = e.symm supplied ≫ map 2 2 smallRingMap :=
  finiteNoncoprimeCRTTupleEquiv_symm_restrict moduli take crtModel castModel 2 2 nonzero supplied

private abbrev noLabels : Fin 0 → J := isEmptyElim
private theorem emptyDiv : 1 ∣ Finset.univ.lcm moduli := by
  change Finset.univ.lcm (moduli ∘ noLabels) ∣ Finset.univ.lcm moduli
  exact Finset.lcm_dvd fun j _ ↦ Finset.dvd_lcm (f := moduli) (Finset.mem_univ (noLabels j))
private abbrev emptyCast : L →+* ZMod 1 := ZMod.castHom emptyDiv _
private abbrev emptyMap : CommRingObjCat.mk L ⟶ CommRingObjCat.mk (ZMod 1) := by
  letI : IsRingHom (↾emptyCast : L ⟶ ZMod 1) := castModel 1 _ emptyDiv
  exact CommRingObjCat.Hom.mk (↾emptyCast)
private abbrev emptyComparison := finiteNoncoprimeCRTTupleEquiv (T := T) (moduli ∘ noLabels)
  2 2 (fun i ↦ isEmptyElim i)

example (c : Fin 2) :
    (emptyComparison.symm (finiteCRTTupleFamilyRestrict moduli noLabels crtModel castModel
      2 2 supplied) ≫
      coord (ZMod 1) 2 2 c) PUnit.unit = 0 ∧
    (e.symm supplied ≫ map 2 2 emptyMap ≫ coord (ZMod 1) 2 2 c) PUnit.unit = 0 :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end HigherTupleFiniteNoncoprimeCRTRestrictionTests
