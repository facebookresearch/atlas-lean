/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ModularSchurNumberOneClass
import MathlibExt.Combinatorics.Additive.ModularSchurNumberPrime

/-! # Tests for modular Schur numbers modulo a prime -/

open MetaMathlibExt

-- With one color the independent one-class threshold rules out extending past `{1}`.
example : modularSchurNumber 5 1 4 = 1 :=
  (modularSchurNumber_one_eq_one_iff 4 5 (by decide) (by decide) (by decide)).2
    (Or.inr (by decide))

-- The general bound for many colors is attained both at and above the cutoff.
example : modularSchurNumber 5 4 4 = 4 ∧ modularSchurNumber 5 5 4 = 4 :=
  ⟨modularSchurNumber_prime_pow_eq 5 1 4 4 (by decide) (by decide) (by decide) (by decide)
      (by decide),
    modularSchurNumber_prime_pow_eq 5 1 5 4 (by decide) (by decide) (by decide) (by decide)
      (by decide)⟩

-- Client: the strict small-color case and both clauses at the common endpoint.
example : modularSchurNumber 5 2 4 = 2 ∧
    modularSchurNumber 5 4 4 = 4 ∧ modularSchurNumber 5 4 4 = 5 - 1 := by
  have h := modularSchurNumber_prime 5 4 (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1 2 (by decide) (by decide), h.1 4 (by decide) (by decide), h.2 4 (by decide)⟩
