/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DelannoyTrinomialLegendre
open MathlibExt.NumberTheory.DelannoyTriangleWanted MetaMathlibExt

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- The discriminant is zero modulo 3, even though it is nonzero as an integer.
example :
    (∑ k ∈ Finset.range 3, (generalizedCentralTrinomial 1 1 k : ZMod 3) * (2 : ZMod 3)⁻¹ ^ k)
      = 0 := by
  have h := sum_generalizedCentralTrinomial_div_pow 3 (by decide) 1 1 2 (by decide)
  rw [legendreSym.eq_pow] at h
  exact h.trans (by decide)

-- The discriminant is 2 modulo 3, a nonsquare. The divisor is negative and nonzero modulo 3.
example :
    (∑ k ∈ Finset.range 3, (generalizedCentralTrinomial (-1) 1 k : ZMod 3) *
      (-1 : ZMod 3)⁻¹ ^ k) = -1 := by
  have h := sum_generalizedCentralTrinomial_div_pow 3 (by decide) (-1) 1 (-1) (by decide)
  rw [legendreSym.eq_pow] at h
  exact h.trans (by decide)

-- The discriminant is a nonzero square modulo the smallest allowed prime.
example :
    (∑ k ∈ Finset.range 3, (generalizedCentralTrinomial 1 2 k : ZMod 3) * (1 : ZMod 3)⁻¹ ^ k)
      = 1 := by
  have h := sum_generalizedCentralTrinomial_div_pow 3 (by decide) 1 2 1 (by decide)
  rw [legendreSym.eq_pow] at h
  exact h.trans (by decide)
