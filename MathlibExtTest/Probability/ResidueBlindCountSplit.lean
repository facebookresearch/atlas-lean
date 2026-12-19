/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ResidueBlindCountSplit
import Mathlib.Tactic

/-!
# Locate movable count factors from two unpaired blank-residue surveys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22.
-/

namespace ResidueBlindCountSplitTest
open MathlibExt.Probability.ResidueBlindCountSplit PowerSeries

-- At moduli two and three, transferring a whole six-count burst between sources
-- hides which source supplied it, even for every refined output bin.
example (k : ℕ) :
    arm 6 k (1 : PowerSeries ℝ) * (1 + X^6) = arm 6 k (1 + X^6) * 1 := by
  let f : PowerSeries ℝ := 1 + X^6
  have th := splitAudit 2 3 (1 : PowerSeries ℝ) f f 1 (by simp) (by simp) (by simp)
  apply th.2 _ k
  apply th.1.mpr
  refine ⟨f, by simp, by simp, ?_⟩
  intro i skip
  have six : ¬ 6 ∣ i := skip
  have a : i ≠ 0 := fun h ↦ six (h ▸ dvd_zero 6)
  have b : i ≠ 6 := by rintro rfl; exact six (dvd_refl 6)
  simp [f, coeff_one, coeff_X_pow, a, b]

end ResidueBlindCountSplitTest
