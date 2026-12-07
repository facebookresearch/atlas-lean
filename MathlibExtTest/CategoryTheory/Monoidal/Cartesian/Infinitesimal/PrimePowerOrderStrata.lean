/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderStrata
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! In `ZMod 16`, orders one and two have the same scalar disk, but order three also
contains `2`. Both comparisons use the actual order inclusions. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimals
open scoped MonObj RingObj

namespace PrimePowerOrderStrataTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod (2 ^ 4)
private abbrev D (k : ℕ) := higherInfinitesimals A k

private theorem hom_power {T : Type} (f : T ⟶ A) (n : ℕ) (z : T) :
    (f ^ n) z = (f z) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change (f ^ n) z * f z = (f z) ^ (n + 1)
    exact (congrArg (· * f z) ih).trans (pow_succ (f z) n).symm

private theorem coordinate_power (k : ℕ) (z : D k) :
    (higherInfinitesimals.ι A k z) ^ (k + 1) = 0 := by
  have h := comp_ι_pow A k (𝟙 (D k))
  rw [Category.id_comp] at h
  exact (hom_power (higherInfinitesimals.ι A k) (k + 1) z).symm.trans
    (ConcreteCategory.congr_hom h z)

private theorem cubed_implies_squared (a : A) (ha : a ^ 3 = 0) : a ^ 2 = 0 := by
  let e := ZMod.finEquiv 16
  have all : ∀ b : Fin 16, e b ^ 3 = 0 → e b ^ 2 = 0 := by decide
  have h := all (e.symm a)
  rw [e.apply_symm_apply] at h
  exact h ha

private def repeatBack : D 2 ⟶ D 1 :=
  lift A 1 (higherInfinitesimals.ι A 2) (ConcreteCategory.ext_apply fun z ↦ by
    rw [hom_power]
    exact cubed_implies_squared _ (coordinate_power 2 z))

private theorem repeated_isIso : IsIso (orderInclusion A (show 1 ≤ 2 by decide)) := by
  refine ⟨⟨repeatBack, ?_, ?_⟩⟩
  · exact (cancel_mono (higherInfinitesimals.ι A 1)).mp (by simp [repeatBack])
  · exact (cancel_mono (higherInfinitesimals.ι A 2)).mp (by simp [repeatBack])

private def fourPoint : PUnit ⟶ D 1 :=
  lift A 1 (↾fun _ ↦ 4) (ConcreteCategory.ext_apply fun z ↦ by
    rw [hom_power]
    change (4 : A) ^ 2 = 0
    decide)

example : (fourPoint ≫ orderInclusion A (show 1 ≤ 2 by decide) ≫
    higherInfinitesimals.ι A 2) PUnit.unit = 4 := by
  simp [fourPoint]

example : (fourPoint ≫ orderInclusion A (show 1 ≤ 2 by decide) ≫ repeatBack ≫
    higherInfinitesimals.ι A 1) PUnit.unit = 4 := by
  simp [repeatBack, fourPoint]

private def twoPoint : PUnit ⟶ D 3 :=
  lift A 3 (↾fun _ ↦ 2) (ConcreteCategory.ext_apply fun z ↦ by
    rw [hom_power]
    change (2 : A) ^ 4 = 0
    decide)

example : (twoPoint ≫ higherInfinitesimals.ι A 3) PUnit.unit = 2 := by simp [twoPoint]

example : twoPoint PUnit.unit ∉ Set.range (orderInclusion A (show 2 ≤ 3 by decide)) := by
  rintro ⟨z, hz⟩
  have hc : higherInfinitesimals.ι A 2 z = 2 := by
    have h := ConcreteCategory.congr_hom (orderInclusion_ι A (show 2 ≤ 3 by decide)) z
    change higherInfinitesimals.ι A 3 (orderInclusion A (show 2 ≤ 3 by decide) z) = _ at h
    rw [hz] at h
    exact h.symm.trans (ConcreteCategory.congr_hom (lift_ι A 3 _ _) PUnit.unit)
  have he := coordinate_power 2 z
  rw [hc] at he
  exact (by decide : (2 : A) ^ 3 ≠ 0) he

private theorem classification_repeated : IsIso (orderInclusion A (show 1 ≤ 2 by decide)) :=
  (isIso_orderInclusion_zmod_primePow_iff (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two
    (by decide) (show 1 ≤ 2 by decide)).2 (by decide)

end PrimePowerOrderStrataTest
