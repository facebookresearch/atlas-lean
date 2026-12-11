/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamanujanSum.CohenShift

open MetaMathlibExt

example (n : ℕ) [NeZero n] : ∑ a : (ZMod n)ˣ, ramanujanSum n (a : ZMod n).val =
    (ArithmeticFunction.moebius n : ℂ) * n.totient := by
  simpa using sum_ramanujanSum_sub_units n 0
