/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.GouyChapmanGEqPrintedOfPos
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Checks for the printed Gouy–Chapman branch at positive charge

With `e = ε = k_B = T = 1`, `C₀ = 1/2`, and `σ = 3/2`, the reduced charge is `3/2` and the
charge ratio is `4/3`. The two radicals in the branch formula are rational in this example,
so the reduced-charge and printed formulas can be compared by exact arithmetic.
-/

namespace DomainsTest.Biology.Biophysics.GouyChapmanGEqPrintedOfPos

open Set WantedExt.Biology.Biophysics.GouyChapmanWanted
open Domains.Biology.Biophysics.GouyChapmanGEqPrintedOfPos

local notation "h₁" => reducedCharge 1 1 1 1 (1 / 2) (3 / 2)
local notation "a₁" => chargeRatio 1 1 1 1 (1 / 2) (3 / 2)

/-- **Independent check at a positive charge.** The reduced-charge formula agrees with the
printed expression, which belongs to `(0, 1)`. -/
example : h₁ / (2 + Real.sqrt (4 + h₁ ^ 2)) = -a₁ + Real.sqrt (1 + a₁ ^ 2) ∧
    -a₁ + Real.sqrt (1 + a₁ ^ 2) ∈ Ioo 0 1 := by
  have hh : h₁ = 3 / 2 := by
    rw [reducedCharge_eq_div_sqrt 1 1 1 1 (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have ha : a₁ = 4 / 3 := by
    have hha := reducedCharge_mul_chargeRatio 1 1 1 1 (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hh] at hha
    calc
      a₁ = 2 / (3 / 2) := (eq_div_iff_mul_eq (by norm_num)).2 ((mul_comm _ _).trans hha)
      _ = 4 / 3 := by norm_num
  rw [hh, ha]
  norm_num [mem_Ioo]

/-- **Client check.** Apply the public theorem to locate the printed branch at this charge. -/
example : -a₁ + Real.sqrt (1 + a₁ ^ 2) ∈ Ioo 0 1 :=
  (g_eq_printed_of_pos 1 1 1 1 (1 / 2) (3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

end DomainsTest.Biology.Biophysics.GouyChapmanGEqPrintedOfPos
