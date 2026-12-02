/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DucciLengthCoprime

open MathlibExt.NumberTheory.DucciWanted

example : ducciMaxLength 5 4 = 1 :=
  ducciMaxLength_eq_one_of_coprime 5 4 (by decide) (by decide) (by decide)

-- A composite modulus confirms that no field hypothesis was introduced.
example : ducciMaxLength 9 4 = 1 :=
  ducciMaxLength_eq_one_of_coprime 9 4 (by decide) (by decide) (by decide)

-- The source excludes modulus1, where the basic tuple is already periodic.
example : ducciMaxLength 1 4 = 0 := Nat.eq_zero_of_le_zero
  (ducciMaxLength_le (m := 1) (n := 4) (α := 0) (β := 1) (by decide) (by decide +kernel))

#print axioms ducciMaxLength_eq_one_of_coprime
