/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.PolychromaticBeerLaw
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.PolychromaticBeerLaw`

With equal incident powers, path length `1` and absorptivities `2` and `1`, the measured
absorbance at concentration `1` is below Beer's value `2`, and with equal absorptivities it is
Beer's value.
-/

namespace DomainsTest.Biology.Biochemistry.PolychromaticBeerLaw

open Domains.Biology.Biochemistry.PolychromaticBeerLaw

-- Unequal absorptivities `2 > 1`: the measured absorbance at `C = 1` is below `2`.
example : -Real.logb 10 ((1 * (10 : ℝ) ^ (-(2 * 1 * 1 : ℝ)) + 1 * (10 : ℝ) ^ (-(1 * 1 * 1 : ℝ))) /
    (1 + 1)) < 2 * 1 * 1 :=
  (polychromatic_absorbance (P₀' := 1) (P₀'' := 1) (b := 1) (ε' := 2) (ε'' := 1) (by norm_num)
    (by norm_num) (by norm_num)).2.2 (by norm_num) 1 (by norm_num)

-- Equal absorptivities give Beer's law `A = ε b C`.
example (C : ℝ) (hC : 0 ≤ C) : -Real.logb 10 ((3 * (10 : ℝ) ^ (-(5 * 2 * C)) +
    7 * (10 : ℝ) ^ (-(5 * 2 * C))) / (3 + 7)) = 5 * 2 * C :=
  (polychromatic_absorbance (P₀' := 3) (P₀'' := 7) (b := 2) (ε' := 5) (ε'' := 5) (by norm_num)
    (by norm_num) (by norm_num)).2.1 rfl C hC

#print axioms polychromatic_absorbance

end DomainsTest.Biology.Biochemistry.PolychromaticBeerLaw
