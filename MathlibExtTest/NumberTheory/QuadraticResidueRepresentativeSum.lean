/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticResidueRepresentativeSum

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- The positive square representatives modulo five are 1 and 4.
example : (∑ x : ZMod 5 with quadraticChar (ZMod 5) x = 1, (x.val : ℤ)) = 5 := by
  have h := ZMod.four_mul_sum_val_quadratic_residues (p := 5) (by decide)
  omega
