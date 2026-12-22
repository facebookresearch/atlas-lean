/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerGcdsInTheMinusFourteenOrder

open MetaMathlibExt

example :
    let s := (⟨0, 1⟩ : Zsqrtd (-14))
    ¬∃ x y : Zsqrtd (-14), x * (2 + 3 * s) + y * (7 + 3 * s) = 1 := by
  have h := (greatest_common_divisors_in_the_minus_fourteen_order 1 1).2.2.2.2.2
  simpa using h.not.mpr (by decide)
