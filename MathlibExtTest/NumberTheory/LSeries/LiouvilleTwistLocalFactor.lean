/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.LiouvilleTwistLocalFactor

/-! Tests for `MathlibExt.NumberTheory.LSeries.LiouvilleTwistLocalFactor`. -/

open MetaMathlibExt

namespace LiouvilleTwistLocalFactorTest

#check @liouvilleTwistLocalFactor_coeff

-- For `u = 1/(1 - X)` (`t = 1`, `q = 0`, `A = 1`, `B = 0`) the even coefficients of
-- `1/((1 - X)(1 + X)) = 1/(1 - X²)` are bounded by `m + 1`.
example (m : ℕ) : ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * m),
    (1 : ℂ) * ((-1) ^ x.2 * 1)‖ ≤ ((m : ℝ) + 1) * 1 ^ m :=
  (liouvilleTwistLocalFactor_coeff (fun _ => 1) 1 0 1 0 1 rfl rfl (fun _ => by ring)
    (by ring) (by ring) (by simp) (by simp)).2 m

end LiouvilleTwistLocalFactorTest
