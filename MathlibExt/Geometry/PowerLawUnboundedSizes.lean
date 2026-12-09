/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power-law bounds along unbounded sizes

On an unbounded set of positive natural numbers, a uniform lower bound with a positive
coefficient and exponent `b` exceeds every positive multiple of exponent `a < b` at
arbitrarily large members. The proof uses growth of the positive power `b - a`,
unboundedness of the set, and the quotient identity for real powers of a positive base.

## Main results

* `WantedExt.Geometry.PowerLawUnboundedSizesWanted.powerLawBoundsAlongUnboundedSizes`,
  declared in this module, gives arbitrarily large strict witnesses and rules out an
  eventual upper bound.

Source: ATLAS, "Power-law bounds along unbounded sizes"; the mathlib Community,
[`tendsto_rpow_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L30-L39)
and [`Real.rpow_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L262-L263).
-/

@[expose] public section

namespace MathlibExt.Geometry.PowerLawUnboundedSizes

/-- On an unbounded set of positive natural numbers, a uniform positive lower bound of
exponent `b` exceeds every positive multiple of exponent `a < b` at arbitrarily large
members. Consequently, no positive multiple of exponent `a` is an eventual upper bound.
This is an unproved claim.

Source: ATLAS, "Power-law bounds along unbounded sizes"; the mathlib Community,
[`tendsto_rpow_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L30-L39)
and [`Real.rpow_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L262-L263). -/
public theorem powerLawBoundsAlongUnboundedSizes
    (S : Set ℕ) (hS_pos : ∀ n ∈ S, 0 < n) (hS_unbounded : ¬ BddAbove S)
    (f : S → ℝ) (a b : ℝ) (hab : a < b)
    (h_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : S, c * Real.rpow ((n : ℕ) : ℝ) b ≤ f n) :
    (∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : S,
      N ≤ (n : ℕ) ∧ C * Real.rpow ((n : ℕ) : ℝ) a < f n) ∧
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : S,
      N ≤ (n : ℕ) → f n ≤ C * Real.rpow ((n : ℕ) : ℝ) a)
    := by
  obtain ⟨c, hc, h_lower⟩ := h_lower
  have h_exceed : ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : S,
      N ≤ (n : ℕ) ∧ C * Real.rpow ((n : ℕ) : ℝ) a < f n := by
    intro C _hC N
    have h_growth : ∀ᶠ x : ℝ in Filter.atTop, C / c < Real.rpow x (b - a) :=
      (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (Filter.eventually_gt_atTop (C / c))
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp h_growth
    obtain ⟨M, hM⟩ := exists_nat_gt R
    obtain ⟨n, hnS, hn⟩ := not_bddAbove_iff.mp hS_unbounded (max N M)
    have hMn : M ≤ n := (le_max_right N M).trans hn.le
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (hS_pos n hnS)
    have h_pow : 0 < Real.rpow (n : ℝ) a := Real.rpow_pos_of_pos hn_pos a
    have h_quot : C / c < Real.rpow (n : ℝ) b / Real.rpow (n : ℝ) a := by
      change C / c < (n : ℝ) ^ b / (n : ℝ) ^ a
      rw [← Real.rpow_sub hn_pos b a]
      exact hR (n : ℝ) (hM.le.trans (Nat.cast_le.mpr hMn))
    have h_strict : C * Real.rpow (n : ℝ) a < c * Real.rpow (n : ℝ) b := by
      simpa only [mul_comm] using (div_lt_div_iff₀ hc h_pow).mp h_quot
    exact ⟨⟨n, hnS⟩, (le_max_left N M).trans hn.le,
      h_strict.trans_le (h_lower ⟨n, hnS⟩)⟩
  refine ⟨h_exceed, ?_⟩
  rintro ⟨C, hC, N, h_upper⟩
  obtain ⟨n, hn, h_strict⟩ := h_exceed C hC N
  exact (not_lt_of_ge (h_upper n hn)) h_strict

end MathlibExt.Geometry.PowerLawUnboundedSizes
