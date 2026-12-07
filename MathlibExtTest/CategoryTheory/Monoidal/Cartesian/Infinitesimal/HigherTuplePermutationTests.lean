/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTuplePermutation
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# A three-cycle and its inverse on native tuple points

Modulo eight, the cycle `0 ↦ 1 ↦ 2 ↦ 0` sends the order-two tuple `(0,2,6)` to
`(6,0,2)`. Its inverse moves the first axis to a different label. At order zero,
the length-one word equations force every coordinate to vanish.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTuplePermutationTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 8
private abbrev D (k : ℕ) := higherInfinitesimalsTuple R k 3
private abbrev T := PUnit
private abbrev cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private def tuplePoint (a : Fin 3 → R) (h : ∀ w : Fin 3 → Fin 3, (∏ j, a (w j)) = 0) :
    T ⟶ D 2 := lift R 2 3 (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
  apply ConcreteCategory.ext_apply
  intro t
  rw [Fin.prod_univ_three]
  have hw := h w
  rw [Fin.prod_univ_three] at hw
  exact hw)

private def asym : Fin 3 → R := ![0, 2, 6]
private theorem asymWords : ∀ w : Fin 3 → Fin 3, (∏ j, asym (w j)) = 0 := by decide
private def firstAxis : Fin 3 → R := ![2, 0, 0]
private theorem axisWordsTest : ∀ w : Fin 3 → Fin 3, (∏ j, firstAxis (w j)) = 0 := by decide

private def read (z : T ⟶ D 2) (i : Fin 3) : R := (z ≫ coord R 2 3 i) PUnit.unit
private abbrev action := permutationAction R 2 3 T

private theorem readAction (a : Fin 3 → R) (h : ∀ w : Fin 3 → Fin 3, (∏ j, a (w j)) = 0)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    read (action.smul σ (tuplePoint a h)) i = a (σ⁻¹ i) := by
  change ((tuplePoint a h ≫ select R 2 (⇑σ⁻¹)) ≫ coord R 2 3 i) PUnit.unit = _
  rw [Category.assoc, select_coord]
  exact ConcreteCategory.congr_hom (lift_coord R 2 3 _ _ (σ⁻¹ i)) PUnit.unit

/-- The non-involutive cycle reads the inverse labels on a tuple with three distinct values. -/
example : read (action.smul cycle (tuplePoint asym asymWords)) 0 = 6 ∧
    read (action.smul cycle (tuplePoint asym asymWords)) 1 = 0 ∧
    read (action.smul cycle (tuplePoint asym asymWords)) 2 = 2 := by
  simp only [readAction]
  decide

/-- A native first-axis point distinguishes the cycle from its inverse at label one. -/
example : read (action.smul cycle (tuplePoint firstAxis axisWordsTest)) 1 = 2 ∧
    read (action.smul cycle⁻¹ (tuplePoint firstAxis axisWordsTest)) 1 = 0 := by
  simp only [readAction]
  decide

private def scalar : T ⟶ higherInfinitesimals R 2 :=
  higherInfinitesimals.lift R 2 (↾fun _ ↦ (2 : R)) (by
    apply ConcreteCategory.ext_apply
    intro t
    change (2 : R) * 2 * 2 = 0
    decide)

example : @FaithfulSMul (Equiv.Perm (Fin 3)) (T ⟶ D 2) action.toSMul := by
  apply permutationAction_faithful R 2 3 scalar
  intro h
  have hcomp : scalar ≫ higherInfinitesimals.ι R 2 = (↾fun _ ↦ (2 : R)) := by
    unfold scalar
    rw [higherInfinitesimals.lift_ι]
  have hcoord := ConcreteCategory.congr_hom hcomp PUnit.unit
  rw [h] at hcoord
  exact (by decide : (0 : R) ≠ 2) hcoord

private theorem zeroCoord (z : T ⟶ D 0) (i : Fin 3) : z ≫ coord R 0 3 i = 0 := by
  have h := prod_coord R 0 3 z (fun _ ↦ i)
  change (∏ _ : Fin 1, z ≫ coord R 0 3 i) = 0 at h
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h
  exact h

/-- At order zero every permutation agrees with the identity on actual native points. -/
example (σ : Equiv.Perm (Fin 3)) (z : T ⟶ D 0) :
    (permutationAction R 0 3 T).smul σ z = z := by
  apply higherInfinitesimalsTuple.hom_ext R 0 3
  intro i
  change (z ≫ select R 0 (⇑σ⁻¹)) ≫ coord R 0 3 i = z ≫ coord R 0 3 i
  rw [Category.assoc, select_coord, zeroCoord z (σ⁻¹ i), zeroCoord z i]

end HigherTuplePermutationTests
