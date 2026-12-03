/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypergeometric
import Mathlib.Data.Nat.Choose.Basic

/-!
# Positivity at zero for the hypergeometric distribution

In a population of size `N` with `n₁ ≤ N` marked items, a sample of size `n₂ ≤ N` drawn without
replacement avoids every marked item with positive probability if and only if `n₁ + n₂ ≤ N`
(including the empty cases `N = 0`, `n₁ = 0`, and `n₂ = 0`).

## References

* D. G. Chapman, *Some properties of the hypergeometric distribution with applications to
  zoological sample censuses*, University of California Publications in Statistics **1**, no. 7
  (1951), 131–160.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Wiley (1968), §II.6.
-/

@[expose] public section

namespace ProbabilityTheory

/-- **Positivity at zero for the hypergeometric distribution** (Chapman 1951; derived from the
hypergeometric mass formula). For natural numbers `N`, `n₁`, and `n₂` satisfying `n₁ ≤ N` and
`n₂ ≤ N`, the real-valued hypergeometric mass at zero,
`hypergeometricReal N n₁ n₂ 0 = C(n₁, 0) C(N - n₁, n₂) / C(N, n₂)`, satisfies
`0 < hypergeometricReal N n₁ n₂ 0 ↔ n₁ + n₂ ≤ N`.

In capture–recapture sampling, this characterizes when the event `m = 0` (at which the
Lincoln–Petersen estimate `n₁ n₂ / m` is undefined) has positive probability.

Sources: D. G. Chapman, "Some properties of the hypergeometric distribution with applications to
zoological sample censuses", Univ. California Publ. Statist. 1 (1951) 131–160; derived. -/
public theorem hypergeometricReal_zero_pos_iff {N n₁ n₂ : ℕ} (hn₁ : n₁ ≤ N)
    (hn₂ : n₂ ≤ N) :
    0 < hypergeometricReal N n₁ n₂ 0 ↔ n₁ + n₂ ≤ N := by
  have hden : (0 : ℝ) < N.choose n₂ := by exact_mod_cast Nat.choose_pos hn₂
  rw [hypergeometricReal_of_le (Nat.zero_le _)]
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul,
    div_pos_iff_of_pos_right hden, Nat.cast_pos]
  rw [Nat.pos_iff_ne_zero, Nat.choose_ne_zero_iff]
  omega

end ProbabilityTheory
