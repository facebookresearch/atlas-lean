/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.PerfectPowerDivisors

open scoped Classical in
example {s : ℂ} (hs : 1 < s.re) (h : 1 < (2 * (s - 1)).re) :
    LSeries (fun n : ℕ => ∑ d ∈ n.divisors.filter (fun d => ∃ a : ℕ, a ^ 2 = d),
      (d : ℂ)) s = riemannZeta s * riemannZeta (2 * (s - 1)) :=
  (Nat.LSeriesHasSum_perfectPowerDivisorSum (by decide : 0 < 2) hs h).LSeries_eq
