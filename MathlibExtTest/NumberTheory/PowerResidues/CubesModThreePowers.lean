/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerResidues.CubesModThreePowers

example : Nat.card {x : (ZMod 27)ˣ // x^3 = 1} = 3 := by
  simpa using ZMod.card_unit_cubes_three_pow 1 1
