/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace WantedExt.Geometry.PowerLawUnboundedSizesWanted

/-- On an unbounded set of positive natural numbers, a uniform positive lower bound of
exponent `b` exceeds every positive multiple of exponent `a < b` at arbitrarily large
members. Consequently, no positive multiple of exponent `a` is an eventual upper bound.
This is an unproved claim.

Source: ATLAS, "Power-law bounds along unbounded sizes"; the mathlib Community,
[`tendsto_rpow_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L30-L39)
and [`Real.rpow_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L262-L263). -/
private theorem_wanted powerLawBoundsAlongUnboundedSizes
    (S : Set ℕ) (hS_pos : ∀ n ∈ S, 0 < n) (hS_unbounded : ¬ BddAbove S)
    (f : S → ℝ) (a b : ℝ) (hab : a < b)
    (h_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : S, c * Real.rpow ((n : ℕ) : ℝ) b ≤ f n) :
    (∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : S,
      N ≤ (n : ℕ) ∧ C * Real.rpow ((n : ℕ) : ℝ) a < f n) ∧
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : S,
      N ≤ (n : ℕ) → f n ≤ C * Real.rpow ((n : ℕ) : ℝ) a)

end WantedExt.Geometry.PowerLawUnboundedSizesWanted
