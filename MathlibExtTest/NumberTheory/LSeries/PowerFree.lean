/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.PowerFree

open scoped Classical in
example : LSeries (fun n : ℕ => if n.IsPowerFree 3 then 1 else 0) 2 =
    riemannZeta 2 / riemannZeta (3 * 2) := by
  simpa using (Nat.LSeriesHasSum_powerFree (s := 2) (by decide : 2 ≤ 3) (by norm_num)).LSeries_eq
