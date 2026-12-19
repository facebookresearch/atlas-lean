/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FiniteCocycleDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GroupTheory

open MathlibExt.GroupTheory

-- A genuine translation action: zero defect recovers the differences of an arbitrary function.
example {G : Type*} [AddGroup G] [Fintype G] (v : G → ℝ) :
    ∃ u : G → ℝ, ∀ h x, u x - u (h + x) = v x - v (h + x) := by
  obtain ⟨u, hu⟩ := exists_transfer_of_finite_cocycle_defect (fun h x => h + x)
    (fun g x => v x - v (g + x)) (fun _ _ => 0) (by simp) (by
      intro g h x
      rw [add_assoc]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  refine ⟨u, fun h x => ?_⟩
  have hzero := hu h x
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hzero
  exact hzero

-- At order three the universal upper bound meets the cyclic lower bound.
example : ∃ c : ZMod 3 → ℝ, c 0 = 0 ∧ (∀ g h, |c (g + h) - c g - c h| ≤ 1) ∧
    (∀ h, |c h| ≤ 2 / 3) ∧ ∃ h, |c h| = 2 / 3 := by
  obtain ⟨c, hzero, hdef, hlower⟩ := cyclic_cocycle_defect_sharp 3
  obtain ⟨u, hu⟩ := exists_transfer_of_finite_cocycle_defect (fun _ : ZMod 3 => id)
    (fun g (_ : Unit) => c g) (fun _ _ => 1) (fun _ => hzero) (fun g h _ => hdef g h)
  have upper (h : ZMod 3) : |c h| ≤ 2 / 3 := by
    have hbound := hu h ()
    norm_num [ZMod.card] at hbound ⊢
    exact hbound
  obtain ⟨h, hh⟩ := hlower u
  refine ⟨c, hzero, hdef, upper, h, le_antisymm (upper h) ?_⟩
  norm_num at hh ⊢
  exact hh

end MathlibExtTest.GroupTheory
