/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RadixDigitStripping

example (n : ℤ) : 7 ∣ n ↔ 7 ∣ n / 10 - 2 * (n % 10) := by
  simpa [sub_eq_add_neg] using Int.dvd_iff_iterate_strip_digit 7 10 (-2) (by decide) 1 n
