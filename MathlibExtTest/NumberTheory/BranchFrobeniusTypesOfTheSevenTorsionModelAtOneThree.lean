/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BranchFrobeniusTypesOfTheSevenTorsionModelAtOneThree

import Mathlib

example :
    (9 * (2 : ℚ) ^ 3 - 18 * 2 ^ 2 + 8 * 2 - 1) ^ 2 - 4 * 2 ^ 7 =
    -(2 - 1) * (4 * 2 - 1) * (2 ^ 2 - 3 * 2 + 1) * (2 ^ 3 - 16 * 2 ^ 2 + 8 * 2 - 1) :=
  MetaMathlibExt.branch_frobenius_types_of_the_seven_torsion_model_at_one_three.2.1 2
