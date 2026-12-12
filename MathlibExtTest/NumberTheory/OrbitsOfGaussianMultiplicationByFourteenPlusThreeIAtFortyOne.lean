/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OrbitsOfGaussianMultiplicationByFourteenPlusThreeIAtFortyOne

open MetaMathlibExt

example :
    let I : Ideal GaussianInt := Ideal.span {((41 ^ 2 : ℕ) : GaussianInt)}
    let a := Ideal.Quotient.mk I (⟨14, 3⟩ : GaussianInt)
    ∃ x : GaussianInt ⧸ I, ∀ d : ℕ, 0 < d → (a ^ d * x = x ↔ 1640 ∣ d) := by
  obtain ⟨x, H, _⟩ := single_cycles_gaussian_fourteen_plus_three_i 2 2 le_rfl
  exact ⟨x, by simpa only [show (41 ^ 2 : ℕ).totient = 1640 by decide +kernel] using H⟩
