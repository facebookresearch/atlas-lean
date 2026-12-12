/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeAdicCubeOfTenAndObstructionAtFive

open MetaMathlibExt

example : ¬∃ x : ℚ_[3], x^3=5 := three_adic_cube_of_ten_and_obstruction_at_five.2.1
