/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.ConnectedGroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic

/-! # Re-marking the threefold circle cover -/

open ConnectedCoverGroup Function Multiplicative
noncomputable section
namespace ConnectedGroupTest
local notation "T" => UnitAddCircle
local notation "M" => Multiplicative T
private local instance pc : PathConnectedSpace M := inferInstanceAs (PathConnectedSpace T)
private local instance lpc : LocallyPathConnectedSpace M :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace
private abbrev triple : M →* M := (nsmulAddMonoidHom (α := T) 3).toMultiplicative
private lemma cover : IsCoveringMap triple :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 3).isCoveringMap
private def third : T := ((1 / 3 : ℝ) : T)
private lemma third_order : addOrderOf third = 3 := AddCircle.addOrderOf_period_div (by decide)
private lemma triple_third : (3 : ℕ) • third = 0 := third_order ▸ addOrderOf_nsmul_eq_zero _
private lemma third_ne : third ≠ 0 := fun h ↦ by have H := third_order; simp [h] at H
private def k : triple.ker := ⟨ofAdd third, triple_third⟩

-- The total space really is a circle, not a universal cover in disguise.
example : ¬SimplyConnectedSpace M := by
  intro h; have : SimplyConnectedSpace T := h
  let w := AddCircle.windingNumberIso (0 : T)
  have eq := Subsingleton.elim (w.symm (ofAdd (1 : ℤ))) 1
  have hh := congrArg w eq; rw [w.apply_symm_apply, w.map_one] at hh
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg toAdd hh)

-- Choose 1/3 as the identity. The product of the two old identities is
-- now -1/3, not zero, and the inverse of the old identity is 2/3.
example : @Mul.mul M (law cover k.val k.property).toMul (1 : M) 1 = k.val⁻¹ ∧
    @Inv.inv M (law cover k.val k.property).toInv (1 : M) = k.val * k.val ∧
    k.val⁻¹ ≠ (1 : M) := by
  have eq := change_identity triple cover k (1 : M) 1
  exact ⟨by simpa only [one_mul, mul_one] using eq.1,
    by simpa only [inv_one, mul_one] using eq.2,
    fun h ↦ third_ne (inv_eq_one.mp h)⟩

-- The deck transformation represented by the same point is ordinary
-- translation by +1/3; evaluating it at the old identity recovers k.
example : kernelDeck triple cover k • (1 : M) = k.val ∧
    (kernelDeck triple cover k) ^ 3 = 1 ∧ kernelDeck triple cover k ≠ 1 := by
  refine ⟨(kernelDeck_apply ..).trans (mul_one _), ?_, ?_⟩
  · rw [← map_pow, ← (kernelDeck triple cover).map_one]; congr 1
    apply Subtype.ext; exact triple_third
  · intro h; exact third_ne (congrArg Subtype.val ((kernelDeck triple cover).map_eq_one_iff.mp h))

end ConnectedGroupTest
