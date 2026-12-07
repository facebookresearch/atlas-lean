/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderIdeal
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-! In modulus sixteen, orders one and two have ideal `(4)`, while order three has `(2)`. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimals
open scoped MonObj RingObj

namespace PrimePowerOrderIdealTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod (2 ^ 4)
private abbrev D (k : ℕ) := higherInfinitesimals A k
private abbrev J (k : ℕ) := primePowerOrderIdeal 2 4 k
private abbrev comparison (k : ℕ) : D k ≃ J k :=
  primePowerOrderIdealEquiv (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two (by decide) k

private theorem ordinary_pow {T : Type} (f : T ⟶ A) (m : ℕ) (t : T) :
    (f ^ m) t = (f t) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ]
    change (f ^ m) t * f t = (f t) ^ (m + 1)
    exact (congrArg (fun a : A ↦ a * f t) ih).trans (pow_succ (f t) m).symm

private def point (k : ℕ) (a : A) (ha : a ^ (k + 1) = 0) : PUnit ⟶ D k :=
  lift A k (↾fun _ ↦ a) (ConcreteCategory.ext_apply fun t ↦
    (ordinary_pow (↾fun _ : PUnit ↦ a) _ t).trans ha)

private theorem point_read (k : ℕ) (a : A) (ha : a ^ (k + 1) = 0) :
    higherInfinitesimals.ι A k (point k a ha PUnit.unit) = a :=
  ConcreteCategory.congr_hom (lift_ι A k _ _) PUnit.unit

private def four : J 1 := ⟨4, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩⟩
private def eight : J 2 := ⟨8, Ideal.mem_span_singleton.mpr ⟨2, by decide⟩⟩
private def two : J 3 := ⟨2, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩⟩

-- Read the repeated inclusion and the strict inclusion on independently lifted native points.
example :
    (comparison 2 (orderInclusion A (show 1 ≤ 2 by decide)
      (point 1 4 (by decide) PUnit.unit))).val = 4 ∧
    (comparison 3 (orderInclusion A (show 2 ≤ 3 by decide)
      (point 2 8 (by decide) PUnit.unit))).val = 8 := by
  constructor
  · change higherInfinitesimals.ι A 2
      (orderInclusion A (show 1 ≤ 2 by decide) (point 1 4 _ PUnit.unit)) = _
    exact (ConcreteCategory.congr_hom (orderInclusion_ι A (show 1 ≤ 2 by decide)) _).trans
      (point_read 1 4 (by decide))
  · change higherInfinitesimals.ι A 3
      (orderInclusion A (show 2 ≤ 3 by decide) (point 2 8 _ PUnit.unit)) = _
    exact (ConcreteCategory.congr_hom (orderInclusion_ι A (show 2 ≤ 3 by decide)) _).trans
      (point_read 2 8 (by decide))

-- An independent native lift at each of the two thresholds reads an actual inverse image.
example : (comparison 2).symm eight = point 2 8 (by decide) PUnit.unit ∧
    (comparison 3).symm two = point 3 2 (by decide) PUnit.unit := by
  constructor
  · apply (comparison 2).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (point_read 2 8 (by decide)).symm
  · apply (comparison 3).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (point_read 3 2 (by decide)).symm

example : (2 : A) ∉ J 2 := by
  intro h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
  let e := ZMod.finEquiv 16
  have excluded : ∀ j : Fin 16, (2 : A) ≠ 4 * e j := by decide
  have hb' : (2 : A) = 4 * e (e.symm b) := by
    rw [e.apply_symm_apply]
    exact hb
  exact excluded _ hb'

example :
    comparison 2 (orderInclusion A (show 1 ≤ 2 by decide) ((comparison 1).symm four)) =
      Submodule.inclusion (primePowerOrderIdeal_mono 2 4 (show 1 ≤ 2 by decide)) four := by
  rw [primePowerOrderIdealEquiv_orderInclusion, Equiv.apply_symm_apply]

-- The additive operation and the inclusion here are those of the ordinary ideals.
example :
    (Submodule.inclusion (primePowerOrderIdeal_mono 2 4 (show 1 ≤ 2 by decide))
      (four + four)).val = (8 : A) ∧
    (Submodule.inclusion (primePowerOrderIdeal_mono 2 4 (show 2 ≤ 3 by decide)) eight).val = 8 ∧
    (two + two).val = (4 : A) := by
  constructor
  · change (4 : A) + 4 = 8
    decide
  · exact ⟨rfl, by change (2 : A) + 2 = 4; decide⟩

example : Nat.card (D 1) = 4 ∧ Nat.card (D 2) = 4 ∧ Nat.card (D 3) = 8 := by
  have count (k : ℕ) := card_disk_zmod_primePower (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    Nat.prime_two (by decide : 0 < 4) k
  exact ⟨count 1, count 2, count 3⟩

private def powerFiber (k : ℕ) : D k ≃ {a : A // a ^ (k + 1) = 0} :=
  (Types.equalizerIso ((𝟙 A : A ⟶ A) ^ (k + 1)) (0 : A ⟶ A)).toEquiv.trans
    (Equiv.subtypeEquivRight (fun a ↦ by
      have h := ordinary_pow (𝟙 A) (k + 1) a
      change ((𝟙 A : A ⟶ A) ^ (k + 1)) a = a ^ (k + 1) at h
      change ((𝟙 A : A ⟶ A) ^ (k + 1)) a = (0 : A) ↔ _
      rw [h]))

private def residues (k : ℕ) : Finset A := Finset.univ.filter fun a ↦ a ^ (k + 1) = 0

private theorem countByPowers (k : ℕ) : Nat.card (D k) = (residues k).card := by
  rw [Nat.card_congr (powerFiber k), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

-- Enumerate the solutions of the actual power equations in the fixed residue ring.
private theorem squaredResidues : residues 1 = {0, 4, 8, 12} := by decide
private theorem cubedResidues : residues 2 = {0, 4, 8, 12} := by decide
private theorem fourthPowerResidues : residues 3 = {0, 2, 4, 6, 8, 10, 12, 14} := by decide

example : Nat.card (D 1) = 4 ∧ Nat.card (D 2) = 4 ∧ Nat.card (D 3) = 8 := by
  rw [countByPowers, countByPowers, countByPowers,
    squaredResidues, cubedResidues, fourthPowerResidues]
  decide

end PrimePowerOrderIdealTest
