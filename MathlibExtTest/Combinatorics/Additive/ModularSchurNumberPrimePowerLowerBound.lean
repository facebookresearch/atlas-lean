/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ModularSchurNumberOneClass
import MathlibExt.Combinatorics.Additive.ModularSchurNumberPrimePowerLowerBound

/-! # Tests for the prime-power lower bound for modular Schur numbers -/

open MetaMathlibExt

-- At the two-color cutoff modulo 3, the independent many-color formula gives exactly 2.
example : modularSchurNumber 3 2 2 = 2 := by
  simpa only [pow_one] using
    modularSchurNumber_prime_pow_eq 3 1 2 2 (by decide) (by decide) (by decide) (by decide)
      (by decide)

-- Modulo 4, one color works for `{1}` but not for `{1, 2}`, since `1 + 1 = 2`.
example : modularSchurNumber 4 1 2 = 1 :=
  (modularSchurNumber_one_eq_one_iff 2 4 (by decide) (by decide) (by decide)).2 (Or.inl rfl)

-- Client: the bound applies modulo 9 with two colors and sums of length 2.
example : 2 ≤ modularSchurNumber (3 ^ 2) 2 2 :=
  le_modularSchurNumber_prime_pow 3 2 2 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
