/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderReduction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The order-two reduction from modulus sixteen to modulus eight misses the point `2`
and sends the point `4` to the nonzero point `4`. The coordinates are computed by
the native scalar equalizer and the ring reduction.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj

namespace PrimePowerOrderReductionTests

open higherInfinitesimals

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Large := ZMod 16
private abbrev Small := ZMod 8
private abbrev ringReduction := ZMod.castHom (by decide : 8 ∣ 16) Small
private abbrev diskReduction : higherInfinitesimals Large 2 ⟶ higherInfinitesimals Small 2 :=
  primePowDiskReduction (p := 2) (m := 3) (n := 4) (by decide) (by decide) (by decide)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) 2

private theorem diskReduction_factors : diskReduction ≫ higherInfinitesimals.ι Small 2 =
    higherInfinitesimals.ι Large 2 ≫ (↾fun a ↦ ringReduction a) := by
  unfold diskReduction primePowDiskReduction
  exact equalizer.lift_ι _ _

private theorem cube_read {T A : Type} [CommRing A] (f : T ⟶ A) (t : T) :
    (f ^ 3) t = (f t) ^ 3 := by
  rw [pow_succ f 2, pow_two f, pow_succ (f t) 2, pow_two (f t)]
  rfl

private def point {A : Type} [CommRing A] (a : A) (h : a ^ 3 = 0) :
    𝟙_ Type ⟶ higherInfinitesimals A 2 :=
  lift A 2 (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ (fun t ↦ by
    rw [cube_read]
    exact h))

private theorem point_read {A : Type} [CommRing A] (a : A) (h : a ^ 3 = 0) :
    higherInfinitesimals.ι A 2 (point a h PUnit.unit) = a :=
  ConcreteCategory.congr_hom (higherInfinitesimals.lift_ι A 2 _ _) PUnit.unit

private abbrev targetTwo := point (2 : Small) (by decide)
private abbrev sourceFour := point (4 : Large) (by decide)
private abbrev targetFour := point (4 : Small) (by decide)

/-- The native target point with coordinate `2` has no preimage. The source cube equation
and the original residue reduction rule out every potential source coordinate. -/
example : ¬ ∃ x : higherInfinitesimals Large 2, diskReduction x = targetTwo PUnit.unit := by
  rintro ⟨x, hx⟩
  have hc := ConcreteCategory.congr_hom diskReduction_factors x
  change higherInfinitesimals.ι Small 2 (diskReduction x) =
    ringReduction (higherInfinitesimals.ι Large 2 x) at hc
  have hv : ringReduction (higherInfinitesimals.ι Large 2 x) = 2 :=
    hc.symm.trans ((congrArg (higherInfinitesimals.ι Small 2) hx).trans (point_read _ _))
  have h := comp_ι_pow Large 2 (𝟙 (higherInfinitesimals Large 2))
  rw [Category.id_comp] at h
  let q : higherInfinitesimals Large 2 ⟶ Large := higherInfinitesimals.ι Large 2
  change q ^ 3 = 0 at h
  have hz : (q ^ 3) x = (0 : Large) :=
    congrArg (fun g : higherInfinitesimals Large 2 ⟶ Large ↦ g x) h
  have hp : (q x) ^ 3 = 0 := (cube_read q x).symm.trans hz
  let e := ZMod.finEquiv 16
  have hall : ∀ a : Fin 16, e a ^ 3 = 0 → ringReduction (e a) ≠ 2 := by decide
  have hh := hall (e.symm (higherInfinitesimals.ι Large 2 x))
  rw [e.apply_symm_apply] at hh
  exact hh hp hv

/-- The source point `4` reduces to the independently defined target point `4`. -/
example : diskReduction (sourceFour PUnit.unit) = targetFour PUnit.unit ∧
    higherInfinitesimals.ι Small 2 (diskReduction (sourceFour PUnit.unit)) = 4 ∧
      (4 : Small) ≠ 0 := by
  have hc := ConcreteCategory.congr_hom diskReduction_factors (sourceFour PUnit.unit)
  change higherInfinitesimals.ι Small 2 (diskReduction (sourceFour PUnit.unit)) =
    ringReduction (higherInfinitesimals.ι Large 2 (sourceFour PUnit.unit)) at hc
  have hv := hc.trans ((congrArg ringReduction (point_read (4 : Large) _)).trans
    (by decide : ringReduction (4 : Large) = 4))
  have hinj := (mono_iff_injective (higherInfinitesimals.ι Small 2)).1 inferInstance
  exact ⟨hinj (hv.trans (point_read _ _).symm), hv, by decide⟩

private abbrev Target4 := ZMod 4
private abbrev ringReduction4 := ZMod.castHom (by decide : 4 ∣ 16) Target4
private abbrev diskReduction4 : higherInfinitesimals Large 2 ⟶ higherInfinitesimals Target4 2 :=
  primePowDiskReduction (p := 2) (m := 2) (n := 4) (by decide) (by decide) (by decide)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) 2

private theorem diskReduction4_factors : diskReduction4 ≫ higherInfinitesimals.ι Target4 2 =
    higherInfinitesimals.ι Large 2 ≫ (↾fun a ↦ ringReduction4 a) := by
  unfold diskReduction4 primePowDiskReduction
  exact equalizer.lift_ι _ _

/-- At the saturation threshold the source point with nonzero coordinate `4` reduces
through the actual equalizer lift to the independently constructed target point `0`. -/
example : higherInfinitesimals.ι Large 2 (sourceFour PUnit.unit) ≠ 0 ∧
    diskReduction4 (sourceFour PUnit.unit) = point (0 : Target4) (by decide) PUnit.unit ∧
    higherInfinitesimals.ι Target4 2 (diskReduction4 (sourceFour PUnit.unit)) = 0 := by
  have hs := point_read (4 : Large) (by decide)
  have hcast : ringReduction4 (4 : Large) = 0 := by decide
  have hf := ConcreteCategory.congr_hom diskReduction4_factors (sourceFour PUnit.unit)
  change higherInfinitesimals.ι Target4 2 (diskReduction4 (sourceFour PUnit.unit)) =
    ringReduction4 (higherInfinitesimals.ι Large 2 (sourceFour PUnit.unit)) at hf
  have ht := hf.trans ((congrArg ringReduction4 hs).trans hcast)
  have hinj := (mono_iff_injective (higherInfinitesimals.ι Target4 2)).1 inferInstance
  exact ⟨fun h ↦ (by decide : (4 : Large) ≠ 0) (hs.symm.trans h),
    hinj (ht.trans (point_read (0 : Target4) (by decide)).symm), ht⟩

/-- The order-two target point `2` modulo four is admissible but has no source lift.
Every possible source coordinate with zero cube reduces to zero. -/
example : ¬ ∃ x : higherInfinitesimals Large 2,
    diskReduction4 x = point (2 : Target4) (by decide) PUnit.unit := by
  rintro ⟨x, hx⟩
  let q : higherInfinitesimals Large 2 ⟶ Large := higherInfinitesimals.ι Large 2
  have hq : q ^ 3 = 0 := by
    simpa only [Category.id_comp] using comp_ι_pow Large 2 (𝟙 (higherInfinitesimals Large 2))
  have hp : (q x) ^ 3 = (0 : Large) := (cube_read q x).symm.trans
    (congrArg (fun g : higherInfinitesimals Large 2 ⟶ Large ↦ g x) hq)
  let e := ZMod.finEquiv 16
  have hall : ∀ a : Fin 16, e a ^ 3 = 0 → ringReduction4 (e a) = 0 := by decide
  have hz := hall (e.symm (q x))
  rw [e.apply_symm_apply] at hz
  have hf := ConcreteCategory.congr_hom diskReduction4_factors x
  change higherInfinitesimals.ι Target4 2 (diskReduction4 x) = ringReduction4 (q x) at hf
  have ht := congrArg (higherInfinitesimals.ι Target4 2) hx
  exact (by decide : (2 : Target4) ≠ 0)
    ((point_read (2 : Target4) (by decide)).symm.trans (ht.symm.trans (hf.trans (hz hp))))

/-- The general saturation law also gives image membership at this threshold. -/
example (y : higherInfinitesimals Target4 2) :
    y ∈ Set.range diskReduction4 ↔ higherInfinitesimals.ι Target4 2 y = 0 :=
  mem_range_primePowDiskReduction_iff_zero (p := 2) (m := 2) (n := 4)
    (by decide) (by decide) (by decide) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) 2 (by decide) y

end PrimePowerOrderReductionTests
