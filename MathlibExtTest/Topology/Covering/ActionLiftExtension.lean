/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.ActionLiftExtension
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Tactic

noncomputable section

open CoverActionLift CoverActionLift.Circle Set Function Multiplicative

namespace ActionLiftExtensionTest

-- Rotating the base by half a turn under the double cover has two lifts, not zero.
example : Nat.card (base (power 2) (rotate 2) ⁻¹' {ofAdd (1 : ZMod 2)}) = 2 := lift_count 2 2 _

private lemma odd_label (a : ZMod (2 * 2)) (h : reduce 2 2 a = 1) : a = 1 ∨ a = 3 := by
  revert a; decide

-- Read the order of the actual upstairs homeomorphism, not merely the order of its base label.
example (u : lifts (power 2) (rotate 2)) (hu : base _ _ u = ofAdd (1 : ZMod 2)) :
    orderOf (upstairs _ _ u) = 4 := by
  obtain ⟨a, rfl⟩ := (rotationEquiv 2 2).surjective u
  have h := congrArg toAdd ((rotation_base 2 2 a).symm.trans hu)
  rw [rotation_upstairs, orderOf_injective _ (rotate_injective (2 * 2))]
  rcases odd_label a.toAdd h with h₁ | h₃
  · rw [show a = ofAdd (1 : ZMod (2 * 2)) from congrArg ofAdd h₁,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  · rw [show a = ofAdd (3 : ZMod (2 * 2)) from congrArg ofAdd h₃, orderOf_ofAdd_eq_addOrderOf]
    exact (ZMod.addOrderOf_coe 3 (by decide : 2 * 2 ≠ 0)).trans (by decide)

example : Surjective (base (power 2) (rotate 2)) ∧ ¬ Nonempty (Compatible (power 2) (rotate 2)) :=
  ⟨all_lift 2 2, fun h ↦ (by decide : ¬ Nat.Coprime 2 2) ((action_iff 2 2).mp h)⟩

-- For the double cover and the three base rotations, both labels 1 and 4 modulo 6 reduce to 1.
-- Only the second respects the order-three relation: it translates upstairs by four sixths.
example (F : Compatible (power 2) (rotate 3)) (z : UnitAddCircle) :
    F.val (ofAdd (1 : ZMod 3)) z = ZMod.toAddCircle (4 : ZMod 6) + z := by
  have h : Nat.Coprime 2 3 := by decide
  rw [eq_coherent 2 3 h F, coherent_apply]
  apply congrArg (fun a : ZMod (2 * 3) ↦ ZMod.toAddCircle a + z)
  apply (ZMod.chineseRemainder h).injective; rw [(ZMod.chineseRemainder h).apply_symm_apply]
  rw [map_ofNat]; decide

example : base _ _ (rotationEquiv 2 3 (ofAdd (1 : ZMod (2 * 3)))) = ofAdd 1 ∧
    orderOf (rotationEquiv 2 3 (ofAdd (1 : ZMod (2 * 3)))) = 6 := by
  refine ⟨(rotation_base 2 3 _).trans ?_, (lift_order 2 3 1).trans (by decide)⟩
  exact congrArg ofAdd (map_one _)

private abbrev rectangle := Prod.map (power 2) (id : UnitAddCircle → UnitAddCircle)
private def swapAxes := Homeomorph.prodComm UnitAddCircle UnitAddCircle
private lemma rectangle_cov : IsCoveringMap rectangle :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap.prodMap
    (Homeomorph.refl _).isCoveringMap

-- The liftable subgroup really can be proper even for a connected regular two-sheet torus cover.
-- An upstairs coordinate swap would supply a continuous global half-angle on the circle.
private lemma no_swap : swapAxes ∉ liftable rectangle (MonoidHom.id _) := by
  rintro h; obtain ⟨H, he⟩ := (mem_liftable rectangle (MonoidHom.id _) swapAxes).mp h
  let f : C(UnitAddCircle, UnitAddCircle) := ⟨fun z ↦ (H (0, z)).1,
    continuous_fst.comp (H.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have sec (z : UnitAddCircle) : power 2 (f z) = z := congrArg Prod.fst (congrFun he (0, z))
  have hp := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
  have same := hp.eq_of_comp_eq (f.continuous.comp hp.continuous) continuous_id
    (funext fun z ↦ sec (power 2 z)) (f 0) (congrArg f (sec 0))
  have inj := (show LeftInverse f (power 2) from congrFun same).injective
  let t := ZMod.toAddCircle (1 : ZMod 2)
  have ht : power 2 t = power 2 0 := by
    change 2 • ZMod.toAddCircle (1 : ZMod 2) = 2 • (0 : UnitAddCircle)
    rw [← map_nsmul, show 2 • (1 : ZMod 2) = 0 by decide, map_zero, nsmul_zero]
  exact (by decide : (1 : ZMod 2) ≠ 0)
    (ZMod.toAddCircle_injective 2 ((inj ht).trans (map_zero _).symm))

example : ¬ Surjective (base rectangle (MonoidHom.id _)) := fun h ↦ no_swap (h swapAxes)

-- The failure can also be read as unequal marked subgroups for every potential target mark.
private instance : LocallyPathConnectedSpace UnitAddCircle :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace

example (e : UnitAddCircle × UnitAddCircle) :
    ¬ ∃ f : rectangle ⁻¹' {swapAxes (rectangle e)},
      (FundamentalGroup.mapOfEq ⟨swapAxes ∘ rectangle, swapAxes.continuous.comp
        rectangle_cov.continuous⟩ (x := e) rfl).range =
      (FundamentalGroup.mapOfEq ⟨rectangle, rectangle_cov.continuous⟩ (x := f.val)
        (y := swapAxes (rectangle e)) f.property).range := fun h ↦ no_swap
    ((liftable_iff_range rectangle (MonoidHom.id _) rectangle_cov swapAxes e).mpr h)

end ActionLiftExtensionTest
