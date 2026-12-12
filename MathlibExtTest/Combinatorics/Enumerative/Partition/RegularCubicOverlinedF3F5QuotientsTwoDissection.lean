/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Expand
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedF3F5QuotientsTwoDissection

/-!
# Substitution in the 2-dissections of `f₃ / f₁` and `f₅ / f₁`

Replacing `q` by `q²` gives the same identities with all Euler indices and monomial degrees
doubled.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularCubicOverlinedF3F5QuotientsTwoDissection

local notation "𝔣" => qEulerProduct

/-- Substitution by `q²` in the 2-dissection of `f₅ / f₁` doubles every Euler index and degree. -/
public theorem doubled_indices :
    𝔣 10 * 𝔣 4 ^ 3 * 𝔣 16 * 𝔣 40 * 𝔣 80 =
      𝔣 2 * (𝔣 4 * 𝔣 16 ^ 2 * 𝔣 40 ^ 3 + X ^ 2 * 𝔣 8 ^ 3 * 𝔣 20 * 𝔣 80 ^ 2) := by
  have h := congrArg (expand 2 (by decide : (2 : ℕ) ≠ 0)) f3_f5_quotients_two_dissection.2.2.1
  simp only [map_mul, map_pow, map_add] at h
  rw [expand_qEulerProduct 2 1 (by decide) one_ne_zero,
    expand_qEulerProduct 2 2 (by decide) (by decide),
    expand_qEulerProduct 2 4 (by decide) (by decide),
    expand_qEulerProduct 2 5 (by decide) (by decide),
    expand_qEulerProduct 2 8 (by decide) (by decide),
    expand_qEulerProduct 2 10 (by decide) (by decide),
    expand_qEulerProduct 2 20 (by decide) (by decide),
    expand_qEulerProduct 2 40 (by decide) (by decide), expand_X] at h
  simpa only [Nat.reduceMul] using h

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularCubicOverlinedF3F5QuotientsTwoDissection
