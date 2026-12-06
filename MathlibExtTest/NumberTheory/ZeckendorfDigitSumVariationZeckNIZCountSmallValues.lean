/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckNIZCountSmallValues

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckNIZCountSmallValues

/-- The pairs `(k, v)` with `v < F_{k+2}`, `i(v) ∈ NIZ_k` and `Δ^{(r)}(i(v)) = d`. -/
private abbrev pairs (r : ℕ) (d : ℤ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.2 < Nat.fib (p.1 + 2) ∧ zeckAdicOfNat p.2 ∈ zeckNIZ r p.1 ∧
    zeckAdicVariation r (zeckAdicOfNat p.2) = d}

-- For the shift `r = 3`, every sufficiently negative value is carried by exactly six pairs.
example : ∃ D : ℤ, ∀ d ≤ D, (pairs 3 d).encard = 6 := by
  obtain ⟨D, hD⟩ := zeckNIZ_count_small_values (r := 3) (by norm_num)
  exact ⟨D, fun d hd => (hD d hd).trans (by norm_num)⟩

/-- For every shift `r ≥ 1`, the set of pairs carrying a sufficiently negative value is finite
and nonempty. -/
private theorem pairs_finite_nonempty {r : ℕ} (hr : 1 ≤ r) :
    ∃ D : ℤ, ∀ d ≤ D, (pairs r d).Finite ∧ (pairs r d).Nonempty := by
  obtain ⟨D, hD⟩ := zeckNIZ_count_small_values hr
  refine ⟨D, fun d hd => ⟨Set.finite_of_encard_eq_coe (hD d hd), ?_⟩⟩
  rw [← Set.encard_ne_zero, hD d hd]
  exact_mod_cast (by omega : 2 * r ≠ 0)

-- For the shift `r = 2`, the value `D - 7` below the threshold is carried by some pair.
example : ∃ D : ℤ, (pairs 2 (D - 7)).Nonempty := by
  obtain ⟨D, hD⟩ := pairs_finite_nonempty (r := 2) (by norm_num)
  exact ⟨D, (hD (D - 7) (by omega)).2⟩

-- For the shift `r = 2`, any two values below the threshold are carried by equally many pairs.
example : ∃ D : ℤ, ∀ d ≤ D, ∀ d' ≤ D, (pairs 2 d).encard = (pairs 2 d').encard := by
  obtain ⟨D, hD⟩ := zeckNIZ_count_small_values (r := 2) (by norm_num)
  exact ⟨D, fun d hd d' hd' => (hD d hd).trans (hD d' hd').symm⟩

end MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckNIZCountSmallValues
