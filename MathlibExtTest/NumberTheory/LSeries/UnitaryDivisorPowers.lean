/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.UnitaryDivisorPowers

example {s : ℂ} (hs : 1 < s.re) : LSeries (fun n : ℕ => (2 : ℂ) ^ n.primeFactors.card) s =
    riemannZeta s ^ 2 / riemannZeta (2 * s) :=
  (MetaMathlibExt.LSeriesHasSum_two_pow_omega hs).LSeries_eq

#print axioms MetaMathlibExt.LSeriesHasSum_unitaryDivisorPow
