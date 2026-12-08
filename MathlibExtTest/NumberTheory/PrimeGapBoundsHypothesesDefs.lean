/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs

namespace WantedExt.NumberTheory.Polymath8b

/-- The zero sequence is supported in every dyadic interval, because its support is empty. -/
example (N : ℝ) : DyadicSupport (0 : ℕ →₀ ℝ) N := by
  simp [DyadicSupport]

/-- A sequence with one nonzero term at `3` is supported in the dyadic interval at scale `2`. -/
example : DyadicSupport (Finsupp.single 3 (1 : ℝ)) 2 := by
  simp [DyadicSupport, Finsupp.support_single_ne_zero]
  norm_num

/-- A sequence with one nonzero term at `1` is not supported in the dyadic interval at scale `5`. -/
example : ¬ DyadicSupport (Finsupp.single 1 (1 : ℝ)) 5 := by
  simp [DyadicSupport, Finsupp.support_single_ne_zero]
  norm_num

/-- The zero function has a subpower bound by any function. -/
example (g : ℝ → ℝ) : SubpowerBound (fun _ ↦ 0) g := by
  simp [SubpowerBound]

/-- The divisor count `τ(6) = 4`, which the divisor–logarithm bound uses. -/
example : (Nat.divisors 6).card = 4 := by
  decide

end WantedExt.NumberTheory.Polymath8b
