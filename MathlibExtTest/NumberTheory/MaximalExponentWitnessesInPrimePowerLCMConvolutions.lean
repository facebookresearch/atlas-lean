/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaximalExponentWitnessesInPrimePowerLCMConvolutions

example :
    let layer : List (ℕ × ℕ) → List (ℕ × ℕ) := fun s =>
      s.flatMap fun z => [2, 4, 8, 3, 9, 5].map fun p =>
        (z.1.lcm p, z.2 + if p ∈ ([8, 9, 5] : List ℕ) then 1 else 0)
    let a := layer^[4] [(1, 0)]
    let b := layer a
    (a.count (360, 3), a.count (360, 4)) = (72, 36) ∧
      (b.count (360, 3), b.count (360, 4), b.count (360, 5)) = (540, 540, 150) := by
  decide +kernel
