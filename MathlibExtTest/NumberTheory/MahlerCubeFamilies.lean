/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MahlerCubeFamilies

open MathlibExt.NumberTheory

example : ∃ x y z : ℤ, 100 < |x| ∧ 100 < |y| ∧ 100 < |z| ∧ x^3 + y^3 + z^3 = -16 :=
  exists_three_large_cubes (a := -2) (by decide) (Or.inr (by decide)) 100

#print axioms mahler_three_cubes
#print axioms werebrusow_three_cubes
#print axioms exists_three_large_cubes
