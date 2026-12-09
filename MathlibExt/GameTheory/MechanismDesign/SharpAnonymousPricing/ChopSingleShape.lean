/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.FamilyStep
public import MathlibExt.GameTheory.MechanismDesign.HullChop
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The shape of a single raised and chopped curve

A wrapper of the public `RevenueCurveLaw.hullChop_shape`; `raiseChop` is `hullChop` by
definition. -/

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- **Raising and chopping preserve Lemma 2 shape.** Given `Lemma2Shape r a`, `r 0 ≤ c ≤ r a`,
`0 ≤ d`, and `d ≤ c`, we have `Lemma2Shape (raiseChop r a c d) a`. -/
theorem lemma2Shape_raiseChop {r : ℝ → ℝ} {a c d : ℝ} (h : Lemma2Shape r a)
    (hc0 : r 0 ≤ c) (hca : c ≤ r a) (_hd0 : 0 ≤ d) (hdc : d ≤ c) :
    Lemma2Shape (raiseChop r a c d) a := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hullChop_shape h.concave h.cont h.zero_nonneg h.pos h.lt_one
    h.mono h.lin hc0 hca hdc
  exact ⟨h1, h2, h4, h.pos, h.lt_one, h5, h6⟩

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
