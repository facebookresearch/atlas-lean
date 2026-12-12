/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.TwoFiberActions
import Mathlib.Tactic

/-! # An integral lift of a turn, and the two-sheeted circle cover -/

open Set MulOpposite CoveringFiberActions
noncomputable section
namespace TwoFiberActionsTest
local notation "T" => UnitAddCircle
private abbrev p := ((↑) : ℝ → T)
private abbrev q := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative
private def e : p ⁻¹' {0} := ⟨0, rfl⟩
private def turn : Path (0 : T) 0 := AddCircle.zsmulLoop 1 0 1
private def a : (FundamentalGroup T 0)ᵐᵒᵖ := op (.fromPath (.mk turn))
private def up : C(unitInterval, ℝ) := ⟨fun t ↦ t.val, continuous_subtype_val⟩
private def down : C(unitInterval, ℝ) :=
  ⟨fun t ↦ t.val - 1, continuous_subtype_val.sub continuous_const⟩
private lemma turn_val (t : unitInterval) : turn t = (t.val : T) := by
  rw [turn, AddCircle.zsmulLoop_apply]; simp
private lemma hu : p ∘ up = turn := funext fun t ↦ (turn_val t).symm
private lemma hd : p ∘ down = turn := by
  funext t; change ((t.val - 1 : ℝ) : T) = turn t
  rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, turn_val]

-- Same mark and same positive loop, opposite endpoints: this is not a choice
-- between two abstractly isomorphic permutation groups.
example : (marked q e a e).val = 1 ∧ (backward q.isCoveringMap 0 a e).val = -1 := by
  constructor
  · rw [marked_at_mark]; exact q.isCoveringMap.monodromy_eq_apply_one hu (by rfl)
  · let n : p ⁻¹' {0} := ⟨-1, (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(-1 : ℤ), by simp⟩⟩
    have h := backward_lift q.isCoveringMap turn down hd n e (by norm_num [down, n])
      (by norm_num [down, e])
    exact congrArg Subtype.val h

-- The two actions really can be equal for a nontrivial cover: the kernel of
-- doubling the circle has exponent two, although its marked fiber has two sheets.
example : let h := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).toMultiplicative
    ∀ e : (fun t : T ↦ (2 : ℕ) • t) ⁻¹' {0}, marked h e = backward h.isCoveringMap 0 := by
  intro h e; apply (actions_eq_iff h e).mpr
  intro g; change (2 : ℕ) • g.toAdd = 0; apply Subtype.ext
  exact g.toAdd.property

end TwoFiberActionsTest
