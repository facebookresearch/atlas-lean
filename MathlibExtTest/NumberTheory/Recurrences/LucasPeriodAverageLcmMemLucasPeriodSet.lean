/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLcmMemLucasPeriodSet
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageThree

public section

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLcmMemLucasPeriodSet

open MetaMathlibExt

/-- The parameters `P = -3`, `Q = 1`, for which `P - Q - 1 = -5`. -/
def params : LucasSequenceParams := ⟨-3, 1, by decide⟩

/-- The parameters `P = 5`, `Q = 4`, for which `P - Q - 1 = 0` and `Q - 1 = 3`. -/
def params' : LucasSequenceParams := ⟨5, 4, by decide⟩

private theorem mem_lucasPeriodSet_of_return {x : ℕ} (hx : 0 < x)
    (h : (x : ℤ) ∣ lucasU params x ∧ (x : ℤ) ∣ lucasU params (x + 1) - 1) :
    x ∈ lucasPeriodSet params :=
  ⟨hx, isCoprime_one_right, (lucasUPeriod_dvd_iff params x x).mpr h⟩

private theorem not_mem_lucasPeriodSet_of_not_return {x : ℕ}
    (h : ¬((x : ℤ) ∣ lucasU params x ∧ (x : ℤ) ∣ lucasU params (x + 1) - 1)) :
    x ∉ lucasPeriodSet params :=
  fun hx => h ((lucasUPeriod_dvd_iff params x x).mp hx.2.2)

private theorem five_mem : 5 ∈ lucasPeriodSet params :=
  mem_lucasPeriodSet_of_return (by decide) (by decide +kernel)

private theorem twentyFive_mem : 25 ∈ lucasPeriodSet params :=
  mem_lucasPeriodSet_of_return (by decide) (by decide +kernel)

private theorem twentyFour_mem : 24 ∈ lucasPeriodSet params :=
  mem_lucasPeriodSet_of_return (by decide) (by decide +kernel)

private theorem thirtySix_mem : 36 ∈ lucasPeriodSet params :=
  mem_lucasPeriodSet_of_return (by decide) (by decide +kernel)

-- Closure without the coprimality condition: `5` and `25` share the factor `5` of
-- `P - Q - 1 = -5`, and the theorem still places `lcm 5 25 = 25` and `5 * 25 = 125` in `S(U)`.
example : Nat.lcm 5 25 ∈ lucasPeriodSet params ∧ 125 ∈ lucasPeriodSet params := by
  obtain ⟨hl, hmn, -⟩ := (lcm_mem_lucasPeriodSet params).1 5 25 five_mem twentyFive_mem
  exact ⟨hl, hmn⟩

-- The coprimality condition holds for `24 * 36 = 864`, while `lcm 24 36 = 72` differs from both
-- factors and from the product. All four moduli get integral averages for every recurrence.
example : Nat.lcm 24 36 = 72 ∧ 864 ∈ lucasPeriodSet params ∧
    (∀ x ∈ ({24, 36, 72, 864} : Finset ℕ),
      x ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params x) := by
  have hlcm : Nat.lcm 24 36 = 72 := by decide
  obtain ⟨-, hmn, havg⟩ := (lcm_mem_lucasPeriodSet params).1 24 36 twentyFour_mem thirtySix_mem
  have hcop : IsCoprime (params.p - params.q - 1) ((24 * 36 : ℕ) : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  refine ⟨hlcm, hmn, ?_⟩
  rw [← hlcm]
  exact havg (Or.inl ⟨by decide, hcop⟩)

-- A sequence-level consequence: every recurrence `w_{k+2} = -3 w_{k+1} - w_k` has its first
-- `864` terms summing to a multiple of `864`.
example (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = -3 * w (k + 1) - w k) :
    (864 : ℤ) ∣ ∑ i ∈ Finset.Icc 1 864, w i := by
  obtain ⟨-, -, havg⟩ := (lcm_mem_lucasPeriodSet params).1 24 36 twentyFour_mem thirtySix_mem
  have hcop : IsCoprime (params.p - params.q - 1) ((24 * 36 : ℕ) : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  exact (havg (Or.inl ⟨by decide, hcop⟩) 864 (by simp)).2 w (fun k => by
    simpa [params, neg_mul, one_mul] using hw k)

-- The least element of `S(U)` divisible by `8` is `24`: the multiples `8` and `16` are not
-- in `S(U)`. Since `24` is coprime to `5`, it is also the least such element of `S'(U)`.
example : IsLeast {x | 8 ∣ x ∧ x ∈ lucasAverageSet params} 24 ∧
    lucasAllAveragesIntegral params 24 := by
  have hleast : IsLeast {x | 8 ∣ x ∧ x ∈ lucasPeriodSet params} 24 := by
    refine ⟨⟨by decide, twentyFour_mem⟩, fun x ⟨h8, hx⟩ => ?_⟩
    by_contra hlt
    obtain ⟨k, rfl⟩ := h8
    have hk : k = 1 ∨ k = 2 := by
      have := hx.1
      omega
    rcases hk with rfl | rfl
    · exact not_mem_lucasPeriodSet_of_not_return (by decide +kernel) hx
    · exact not_mem_lucasPeriodSet_of_not_return (by decide +kernel) hx
  exact (lcm_mem_lucasPeriodSet params).2 8 24 (by decide) hleast
    (Or.inl ⟨by decide, Int.isCoprime_iff_gcd_eq_one.mpr (by decide)⟩)

-- The branch `P - Q - 1 = 0`. Here `U_n = (4 ^ n - 1) / 3`, and a member of `S(U)` coprime to
-- `Q - 1 = 3` must be `1` (its least prime factor `p` would satisfy `4 ≡ 1 [MOD p]`), so the
-- condition is met only by `c = 1`, the least element of `S(U)` divisible by `1`.
example : IsLeast {x | 1 ∣ x ∧ x ∈ lucasAverageSet params'} 1 ∧
    lucasAllAveragesIntegral params' 1 := by
  have hone : 1 ∈ lucasPeriodSet params' :=
    ⟨by decide, isCoprime_one_left, (lucasUPeriod_dvd_iff params' 1 1).mpr (by decide)⟩
  have hleast : IsLeast {x | 1 ∣ x ∧ x ∈ lucasPeriodSet params'} 1 :=
    ⟨⟨dvd_rfl, hone⟩, fun x ⟨_, hx⟩ => hx.1⟩
  exact (lcm_mem_lucasPeriodSet params').2 1 1 (by decide) hleast
    (Or.inr ⟨by decide, isCoprime_one_right⟩)

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLcmMemLucasPeriodSet

end
