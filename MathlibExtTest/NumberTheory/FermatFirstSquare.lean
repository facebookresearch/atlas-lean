/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FermatFirstSquare

example : (78 : ℕ)^2 = 6077 + 7 ∧ (79 : ℕ)^2 = 6077 + 164 ∧ (80 : ℕ)^2 = 6077 + 323 ∧
    (81 : ℕ)^2 = 6077 + 22^2 ∧ 81-22=59 ∧ 81+22=103 ∧ 59*103=6077 := by decide
