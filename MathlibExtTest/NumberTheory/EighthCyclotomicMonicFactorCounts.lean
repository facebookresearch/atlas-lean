/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EighthCyclotomicMonicFactorCounts

open Polynomial MetaMathlibExt

example : Nat.card {g : (ZMod 51)[X] // g.Monic ∧ g.natDegree = 2 ∧ g ∣ X ^ 4 + 1} = 12 := by
  rw [eighth_cyclotomic_monic_divisor_count 51 2 (by decide)]
  decide +kernel
