/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ResidueFibersOfLenstrasCubicCover

open Finset

-- Count the roots directly from the integral cubic; no division in a residue ring is needed.
example :
    let count (m u : ℕ) := ((range m).filter fun x ↦
      (x ^ 3 + 2 * x ^ 2) % m = (15 * x + 4 * u) % m).card
    let freq (k : ℕ) := ((range 13).filter fun u ↦ count 13 u = k).card
    (freq 0, freq 1, freq 2, freq 3) = (4, 6, 2, 1) ∧ count (11 ^ 3) 9 = 12 := by
  decide +kernel
