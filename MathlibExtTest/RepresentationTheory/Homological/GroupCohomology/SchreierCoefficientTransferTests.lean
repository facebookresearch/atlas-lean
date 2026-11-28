/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferArbitraryLowDegree
import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferDegreeThreeNaturality
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferNorm
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
meta import Mathlib.Tactic.NormNum

/-!
# Coefficient naturality of a nonzero ternary transfer

The order-three group maps to its universe-lifted copy, and the transversal of its kernel
has three representatives. The coefficient map from the trivial integer-pair representation
to the trivial integer representation sends `(x, y)` to `x + 2 * y`. The raw ternary cochain
with value `(2, 3)` transfers to `(6, 9)`, and coefficient naturality then gives the nonzero
value `24` in the target. The general degree-three tuple transfer has the same value through
its canonical comparison with the ternary formula.
-/

open CategoryTheory groupCohomology
open scoped BigOperators

noncomputable section
set_option autoImplicit false

namespace SchreierCoefficientTransferTests

private abbrev G := Multiplicative (ZMod 3)
private abbrev Q := ULift.{1} G

private abbrev liftHom : G →* Q where
  toFun := ULift.up
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma lift_surjective : Function.Surjective liftHom := fun q => ⟨q.down, rfl⟩
private abbrev H := liftHom.ker
private def T : H.RightTransversal := default

private instance : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) (T.2.finite_right)

private def quotientCoordinate : Q ≃ ZMod 3 where
  toFun q := q.down.toAdd
  invFun x := ULift.up (Multiplicative.ofAdd x)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma transversal_card : Fintype.card (T : Set G) = 3 :=
  (Fintype.card_congr (rightTransversalEquivCodomain liftHom lift_surjective T)).trans
    ((Fintype.card_congr quotientCoordinate).trans (by decide))

private abbrev A : Rep ℤ G := Rep.trivial ℤ G (ℤ × ℤ)
private abbrev B : Rep ℤ G := Rep.trivial ℤ G ℤ

private abbrev coefficientLinearMap : (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.fst ℤ ℤ ℤ + (2 : ℤ) • LinearMap.snd ℤ ℤ ℤ

private abbrev coefficientMap : A ⟶ B := Rep.ofHom ⟨coefficientLinearMap, fun _ => rfl⟩
private def z : H × H × H → A := fun _ => ((2, 3) : ℤ × ℤ)

private lemma transferred_pair :
    corestrictionCochainThree A T z (1, 1, 1) = ((6, 9) : ℤ × ℤ) := by
  rw [corestrictionCochainThree_apply]
  simp only [z, Representation.trivial_apply]
  rw [Finset.sum_const, Finset.card_univ, transversal_card]
  rfl

private lemma transferred_coefficient :
    corestrictionCochainThree B T (fun p => coefficientMap.hom (z p)) (1, 1, 1) =
      (24 : ℤ) := by
  have h := congrFun (corestrictionCochainThree_naturality coefficientMap T z)
    (1, 1, 1)
  rw [transferred_pair] at h
  exact h.symm.trans (by rfl)

example : Fintype.card (T : Set G) = 3 := transversal_card

example : coefficientMap.hom ((2, 3) : ℤ × ℤ) = (8 : ℤ) := rfl

example : corestrictionCochainThree A T z (1, 1, 1) = ((6, 9) : ℤ × ℤ) :=
  transferred_pair

example :
    corestrictionCochain A T 3 (fun x => z (x 0, x 1, x 2)) ![1, 1, 1] =
      ((6, 9) : ℤ × ℤ) :=
  (corestrictionCochain_three_apply A T z 1 1 1).trans transferred_pair

example :
    corestrictionCochainThree B T (fun p => coefficientMap.hom (z p)) (1, 1, 1) =
      (24 : ℤ) := transferred_coefficient

example : corestrictionCochainThree B T (fun p => coefficientMap.hom (z p)) ≠ 0 := by
  intro h
  have he := congrFun h (1, 1, 1)
  rw [transferred_coefficient] at he
  exact (by norm_num : (24 : ℤ) ≠ 0) he

end SchreierCoefficientTransferTests
