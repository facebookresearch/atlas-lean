/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ModularSchurNumberOneClass
import MathlibExt.Combinatorics.Additive.ModularSchurNumberThree
import MathlibExt.Combinatorics.Additive.ModularSchurNumberVanishing

/-! # Tests for modular Schur numbers modulo 3 -/

open MetaMathlibExt

-- The singleton obstruction applies at arity 4, even with two colors.
example : modularSchurNumber 3 2 4 = 0 :=
  (modularSchurNumber_eq_zero_iff 3 2 4 (by decide) (by decide) (by decide)).mpr (by decide)

-- The one-color threshold gives the arity-2 value.
example : modularSchurNumber 3 1 2 = 1 :=
  (modularSchurNumber_one_eq_one_iff 2 3 (by decide) (by decide) (by decide)).mpr (Or.inl rfl)

-- At the two-color cutoff, the prime-power equality gives the arity-3 value.
example : modularSchurNumber 3 2 3 = 2 :=
  modularSchurNumber_prime_pow_eq 3 1 2 3 Nat.prime_three (by decide) (by decide) (by decide)
    (by decide)

-- Client: the value remains 2 with a third color, here at arity 2.
example : modularSchurNumber 3 3 2 = 2 :=
  ((modularSchurNumber_three 3 2 (by decide) (by decide)).2 (by decide)).2 (by decide)

-- The congruence branch of the companion also applies with zero colors.
example : modularSchurNumber 3 0 4 = 0 :=
  (modularSchurNumber_three_all_colors 0 4 (by decide)).1 (by decide)

-- The noncongruence branch gives the same value at positive color counts.
example : modularSchurNumber 3 2 3 = 2 :=
  ((modularSchurNumber_three_all_colors 2 3 (by decide)).2 (by decide)).2 (by decide)
