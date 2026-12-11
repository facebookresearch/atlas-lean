/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetIsLeastOfEvenP
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Least multiples and excluded averages with an odd prime square

These tests apply Theorem 2.20 to `U(4, 1)` and `U(10, 1)` with `n₁ = 9`, including both
positive branches and the exclusion branch. Nondegeneracy follows from the norms of the roots.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.20.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetIsLeastOfEvenP

public section

open MetaMathlibExt

private theorem nondegenerate_of_two_lt (P : ℤ) (hP : 2 < P) :
    IsNondegenerateLucasPair P 1 := by
  refine ⟨by decide, ?_⟩
  intro α β hsum hprod hfinite
  have hβ : β ≠ 0 := by
    rintro rfl
    norm_num at hprod
  have hn := hfinite.norm_eq_one
  rw [norm_div] at hn
  have heq : ‖α‖ = ‖β‖ := (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)).mp hn
  have hprodNorm : ‖α‖ * ‖β‖ = 1 := by
    rw [← norm_mul, hprod]
    norm_num
  have hβnorm : ‖β‖ = 1 := by nlinarith [norm_nonneg β]
  have hbound := norm_add_le α β
  rw [hsum, heq, hβnorm, Complex.norm_intCast] at hbound
  have hP' : (2 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hpositive : 0 ≤ (P : ℝ) := by linarith
  rw [abs_of_nonneg hpositive] at hbound
  linarith

private abbrev positiveParams : LucasSequenceParams := ⟨4, 1, by decide⟩

private abbrev excludedParams : LucasSequenceParams := ⟨10, 1, by decide⟩

private theorem congruences (P : ℤ) (hP : P ≡ -2 [ZMOD 3]) :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 9 → P ≡ -2 [ZMOD ℓ] ∧ -(1 : ℤ) ≡ -1 [ZMOD ℓ] := by
  intro ℓ hℓ hl
  have hl3 : ℓ ∣ 3 := hℓ.dvd_of_dvd_pow (by simpa using hl : ℓ ∣ 3 ^ 2)
  have heq := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp hl3
  subst ℓ
  exact ⟨hP, Int.ModEq.refl _⟩

/-- The least average-set multiple of eighteen is thirty-six for `U(4, 1)`. -/
theorem positive_k_one :
    let params : LucasSequenceParams := ⟨4, 1, by decide⟩
    IsLeast {x | 18 ∣ x ∧ x ∈ lucasPeriodSet params} 18 ∧
    IsLeast {x | 18 ∣ x ∧ x ∈ lucasAverageSet params} 36 ∧
    lucasAllAveragesIntegral params 36 := by
  have h := lucasPeriodSet_isLeast_of_even_p positiveParams
    (nondegenerate_of_two_lt 4 (by decide)) (by decide) 1 9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (congruences 4 (by decide))
  exact ⟨by simpa using h.2.1, by simpa using (h.2.2.2 (by decide)).1 rfl⟩

/-- Thirty-six is itself the least average-set multiple for `U(4, 1)`. -/
theorem positive_k_two :
    let params : LucasSequenceParams := ⟨4, 1, by decide⟩
    IsLeast {x | 36 ∣ x ∧ x ∈ lucasPeriodSet params} 36 ∧
    IsLeast {x | 36 ∣ x ∧ x ∈ lucasAverageSet params} 36 ∧
    lucasAllAveragesIntegral params 36 := by
  have h := lucasPeriodSet_isLeast_of_even_p positiveParams
    (nondegenerate_of_two_lt 4 (by decide)) (by decide) 2 9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (congruences 4 (by decide))
  exact ⟨by simpa using h.2.1, by simpa using (h.2.2.2 (by decide)).2 (by decide)⟩

/-- Eighteen lies in the period set for `U(10, 1)` but has no average-set multiples. -/
theorem excluded_even_multiples :
    let params : LucasSequenceParams := ⟨10, 1, by decide⟩
    IsLeast {x | 18 ∣ x ∧ x ∈ lucasPeriodSet params} 18 ∧
    ¬ ∃ x, 18 ∣ x ∧ x ∈ lucasAverageSet params := by
  have h := lucasPeriodSet_isLeast_of_even_p excludedParams
    (nondegenerate_of_two_lt 10 (by decide)) (by decide) 1 9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (congruences 10 (by decide))
  exact ⟨by simpa using h.2.1, by simpa using h.2.2.1 (by decide)⟩

end

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetIsLeastOfEvenP
