/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePowerEulerCriterion

open MathlibExt.NumberTheory

example (u : (ZMod 25)ˣ) : u ^ 10 = 1 ↔ IsSquare u :=
  (prime_power_euler_criterion (p := 5) (e := 2) (by decide) (by decide) (by decide) u).1

#print axioms prime_power_euler_criterion
