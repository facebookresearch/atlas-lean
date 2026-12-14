/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosStrausMordell840

open MathlibExt.NumberTheory

-- This prime is 13 modulo 20, so the five-modulus construction applies.
example : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / 73 = 1/x + 1/y + 1/z :=
  erdosStraus_of_mod_840 73 (by decide) (by decide)

-- Being in the omitted list is not a claim of nonsolvability.
example : 121 % 840 ∈ ({1, 121, 169, 289, 361, 529} : Finset ℕ) := by decide

#print axioms erdosStraus_of_mod_840
