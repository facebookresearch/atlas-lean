/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfFourDvd
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageThree

/-! # Tests for multiples of four in the Lucas average set -/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfFourDvd

open MetaMathlibExt

-- The pair `(P, Q) = (12, 13)` is nondegenerate: `‖α / β‖ = 1` would force
-- `‖α‖ = ‖β‖ = √13`, contradicting `‖α + β‖ = 12 > 2 √13`.
private theorem nondegenerate_twelve_thirteen : IsNondegenerateLucasPair 12 13 := by
  refine ⟨by norm_num, fun α β hsum hprod hfin => ?_⟩
  have hβ0 : β ≠ 0 := by
    rintro rfl
    norm_num at hprod
  have hαβ : ‖α‖ = ‖β‖ := by
    have hnorm := hfin.norm_eq_one
    rw [norm_div] at hnorm
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ0)).mp hnorm
  have hprod_norm : ‖β‖ * ‖β‖ = 13 := by
    have h := congrArg norm hprod
    rw [norm_mul, hαβ] at h
    norm_num at h
    exact h
  have htri := norm_add_le α β
  rw [hsum, hαβ] at htri
  norm_num at htri
  nlinarith [norm_nonneg β]

/-- The Lucas parameters `(P, Q) = (12, 13)`: `P ≡ 0` and `Q ≡ 1` modulo `4` and modulo `3`. -/
private def params : LucasSequenceParams := ⟨12, 13, by decide⟩

-- `k = 2`, `n₁ = 3`: the odd prime `3` divides `n = 12`.
private theorem twelve :
    IsLeast {x | 2 ^ 2 * 3 ∣ x ∧ x ∈ lucasAverageSet params} (2 ^ 2 * 3) ∧
    IsLeast {x | 2 ^ 2 * 3 ∣ x ∧ x ∈ lucasPeriodSet params} (2 ^ 2 * 3) ∧
    lucasAllAveragesIntegral params (2 ^ 2 * 3) := by
  refine isLeast_lucasAverageSet_of_four_dvd params nondegenerate_twelve_thirteen 2 3 le_rfl
    (by decide) (by decide) (by decide) fun ℓ hℓ hℓ3 => ?_
  rw [(Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp hℓ3]
  decide

-- Every multiple of `12` in the average set is at least `12`, and `12` belongs to it.
example : 12 ∈ lucasAverageSet params ∧
    ∀ x ∈ lucasAverageSet params, 12 ∣ x → 12 ≤ x :=
  ⟨twelve.1.1.2, fun _ hx h12 => twelve.1.2 ⟨h12, hx⟩⟩

-- The period of the Lucas sequence modulo `12` divides `12`.
example : lucasUPeriod params 12 ∣ 12 := twelve.2.1.1.2.2.2

-- Applied to the companion sequence `V(12, 13)`: `12 ∣ V_1 + ⋯ + V_12`.
example : (12 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 12, lucasV params i :=
  twelve.2.2 (lucasV params) fun _ => rfl

-- `k = 2`, `n₁ = 9`: the odd part is a prime power, so `36` is in the average set.
example : 36 ∈ lucasAverageSet params := by
  refine (isLeast_lucasAverageSet_of_four_dvd params nondegenerate_twelve_thirteen 2 9 le_rfl
    (by decide) (by decide) (by decide) fun ℓ hℓ hℓ9 => ?_).1.1.2
  have hℓ3 : ℓ ∣ 3 := hℓ.dvd_of_dvd_pow (n := 2) hℓ9
  rw [(Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp hℓ3]
  decide

-- `k = 3`, `n₁ = 1`: the power of two exceeds `4`, and every recurrence has integral
-- average at `8`.
example : lucasAllAveragesIntegral params 8 :=
  (isLeast_lucasAverageSet_of_four_dvd params nondegenerate_twelve_thirteen 3 1 (by decide)
    (by decide) (by decide) (by decide) fun _ hℓ hℓ1 => absurd hℓ1 hℓ.not_dvd_one).2.2

-- The hypothesis `k ≥ 2` is needed: `2` is not in the average set, since `U_1 + U_2 = 13`.
example : 2 ∉ lucasAverageSet params := fun h => absurd h.2 (by decide)

-- The hypothesis `Q ≡ 1 [ZMOD 4]` is needed: for `(P, Q) = (12, 3)` one has `P ≡ 0 [ZMOD 4]`,
-- but `U_1 + U_2 + U_3 + U_4 = 1810` is not divisible by `4`.
example : 4 ∉ lucasAverageSet ⟨12, 3, by decide⟩ := fun h => absurd h.2 (by decide)

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfFourDvd
