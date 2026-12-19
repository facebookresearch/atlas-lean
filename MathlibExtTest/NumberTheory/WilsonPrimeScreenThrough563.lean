/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WilsonPrimeScreenThrough563

open MetaMathlibExt

example : 563^2 ∣ (562 : ℕ).factorial+1 :=
  ((wilson_prime_screen_through_563.1 563 le_rfl).mpr (by decide)).2
