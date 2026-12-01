/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace OpenProblem30004460

/-- Every nontrivial zero of the Riemann zeta function lies on the critical line. -/
def statement : Prop :=
  ∀ s : ℂ,
      riemannZeta s = 0 →
      s ≠ 1 →
      (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
      s.re = (1 : ℝ) / 2

end OpenProblem30004460
