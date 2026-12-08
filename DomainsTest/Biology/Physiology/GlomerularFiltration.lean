/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.GlomerularFiltration
import Mathlib.Tactic.NormNum

/-!
# Tests for the glomerular filtration rate and filtration fraction

A plasma flow falling linearly from `4` to `3` along the capillary filters `1`, a quarter of
the entering flow; with no entering flow the filtration fraction is `0` by the division
convention.
-/

open Domains.Biology.Physiology.GlomerularFiltration

namespace DomainsTest.Biology.GlomerularFiltration

/-- A flow falling linearly from `4` to `3` filters `1`. -/
example : sngfr (fun x => 4 - x) = 1 := by
  norm_num [sngfr]

/-- That is a quarter of the entering flow. -/
example : filtrationFraction (fun x => 4 - x) = 1 / 4 := by
  norm_num [filtrationFraction, sngfr]

/-- A constant flow filters nothing. -/
example (c : ℝ) : sngfr (fun _ => c) = 0 := by
  simp [sngfr]

/-- With no entering flow the filtration fraction is `0`. -/
example (Qp : ℝ → ℝ) (h : Qp 0 = 0) : filtrationFraction Qp = 0 := by
  simp [filtrationFraction, h]

end DomainsTest.Biology.GlomerularFiltration
