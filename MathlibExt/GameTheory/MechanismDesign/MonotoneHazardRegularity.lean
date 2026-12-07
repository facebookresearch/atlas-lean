/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualValuation
import Mathlib.Tactic.Linarith

/-! # Monotone hazards and regular virtual values

A density with a nondecreasing positive hazard has strictly increasing virtual value on
intervals where its survival probability is positive. The identity uses reciprocal hazard,
so the condition is imposed below the right endpoint, not where the survival is zero.

Source: Hartline and Roughgarden, “Simple versus Optimal Mechanisms”, EC 2009, §2;
Myerson, “Optimal Auction Design”, 1981, (5.1).
-/

@[expose] public section

open Set

namespace MathlibExt.GameTheory.MechanismDesign.SingleParameter

/-- On the portion `s` of the support with positive density and survival, a nondecreasing
hazard implies a strictly increasing virtual value. The virtual value is Myerson's for the
normalized density `f` on `[a,b]`; the survival at `t` is `1 - ∫ u in a..t, f u`. -/
theorem strictMonoOn_virtualValue_of_monotoneOn_hazard {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∫ u in a..b, f u = 1) {s : Set ℝ} (hpos : ∀ t ∈ s, 0 < f t)
    (hsurv : ∀ t ∈ s, 0 < 1 - ∫ u in a..t, f u)
    (hmono : MonotoneOn (fun t => f t / (1 - ∫ u in a..t, f u)) s) :
    StrictMonoOn (virtualValue f a b hf) s := by
  intro x hx y hy hxy
  have h := inv_anti₀ (div_pos (hpos x hx) (hsurv x hx)) (hmono hx hy hxy.le)
  simp only [inv_div] at h
  simp only [virtualValue]
  linarith

end MathlibExt.GameTheory.MechanismDesign.SingleParameter
