/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinSelbergLocal

/-! Tests for `MathlibExt.NumberTheory.ModularForms.RankinSelbergLocal`. -/

open MetaMathlibExt PowerSeries

namespace RankinSelbergLocalTest

#check @rankinSelberg_local_identity

/-- At a prime dividing the level (`q = 0`), the coefficients are the powers of `t` and the
identity reads `(Σ t^k X^k)(Σ (-t)^k X^k) = Σ t^{2j} X^{2j}` up to the trivial `ζ`-factors. -/
example (t : ℂ) :
    mk (fun k => t ^ k) * mk (fun k => (-1) ^ k * t ^ k) *
        mk (fun k => if Even k then (0 : ℂ) ^ (k / 2) else 0) ^ 2 =
      mk (fun k => if Even k then (t ^ (k / 2)) ^ 2 else 0) *
        mk (fun k => if 4 ∣ k then (0 : ℂ) ^ (k / 2) else 0) :=
  rankinSelberg_local_identity (t := t) (q := 0) (b := fun k => t ^ k) (by simp) (by simp)
    (fun k => by ring)

end RankinSelbergLocalTest
