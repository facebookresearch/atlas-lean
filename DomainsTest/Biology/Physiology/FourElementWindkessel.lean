/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.FourElementWindkessel

/-!
# Tests for the four-element Windkessel model

With a constant inflow `q`, the steady state carries all the flow through the inertance
(`Q_L = q`), and the chamber and arterial pressures are both `q R`.
-/

namespace DomainsTest.Biology.Physiology.FourElementWindkessel

open MathlibExt.Biology.Physiology.Windkessel

example (R C Z_c L q : ℝ) (hR : R ≠ 0) :
    IsFourElementWindkessel R C Z_c L (fun _ => q) (fun _ => q) (fun _ => q * R)
      (fun _ => q * R) := by
  intro t _
  refine ⟨0, 0, hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _, by ring, ?_, by ring⟩
  rw [mul_div_assoc, div_self hR]
  ring

end DomainsTest.Biology.Physiology.FourElementWindkessel
