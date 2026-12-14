/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Quantum.Shor.GoodOutcomes

/-! # Tests for `CSLibExt.Algorithms.Quantum.Shor.GoodOutcomes` -/

namespace CSLibExtTest.Algorithms.Quantum.Shor.GoodOutcomes

open Cslib.Shor

/-- With `r = 6` and `q = 64`, the outcome `c = 53` has ordinary residue `6 · 53 mod 64 = 62` but
centered residue `-2`, and it is good for `d = 5` since `6 · 53 - 5 · 64 = -2`. -/
example : (6 * 53 : ℤ) % 64 = 62 ∧ centeredResidue (6 * 53) 64 = -2 ∧ IsGoodFor 6 64 53 5 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold IsGoodFor
  decide

/-- With `r = 6` and `q = 64`, the outcome `c = 0` has centered residue `0`, so it is good, but it
is good for `d = 0` and not for `d = 1`: `|6 · 0 - 1 · 64| = 64`. -/
example : centeredResidue (6 * 0) 64 = 0 ∧ IsGood 6 64 0 ∧ ¬ IsGoodFor 6 64 0 1 := by
  refine ⟨by decide, ⟨0, by unfold IsGoodFor; decide⟩, ?_⟩
  unfold IsGoodFor
  decide

/-- The goodness test through the centered residue, at `r = 6`, `q = 64`, `c = 53`. -/
example : IsGood 6 64 53 := (isGood_iff (by norm_num)).2 (by decide)

end CSLibExtTest.Algorithms.Quantum.Shor.GoodOutcomes
