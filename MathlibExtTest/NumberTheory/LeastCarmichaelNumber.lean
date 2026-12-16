/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastCarmichaelNumber

example : Nat.IsCarmichael 561 := Nat.isLeast_isCarmichael.1

-- The base-2 pseudoprime 341 is still below the cutoff.
example : ¬ Nat.IsCarmichael 341 := fun h ↦
  (by decide : ¬ 561 ≤ 341) (Nat.isLeast_isCarmichael.2 h)
