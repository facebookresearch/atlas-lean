/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for least multiples in `S(U)` and the orbit lcm

Exact periods give the orbits `2 → 3 → 4 → 3` for `U(3, 1)` and `4 → 2 → 2`
for `U(4, 3)`. Their least closing steps and orbit lcms determine concrete least
period-set multiples. The first has integral averages at `12`. The second fails
the coprimality and average conclusions at `4`. A corollary proves that the
zero-coefficient branch forces `n = c = 1`, and that boundary is checked explicitly.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.8.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm

open MetaMathlibExt

private def testParams_ne : LucasSequenceParams := ⟨3, 1, by decide⟩

private def testParams_eq : LucasSequenceParams := ⟨4, 3, by decide⟩

private theorem fields_ne : testParams_ne.p = 3 ∧ testParams_ne.q = 1 := by
  with_unfolding_all exact ⟨rfl, rfl⟩

private theorem fields_eq : testParams_eq.p = 4 ∧ testParams_eq.q = 3 := by
  with_unfolding_all exact ⟨rfl, rfl⟩

private theorem terms_ne : lucasU testParams_ne 2 = 3 ∧
    lucasU testParams_ne 3 = 8 ∧ lucasU testParams_ne 4 = 21 ∧
    lucasU testParams_ne 5 = 55 := by
  norm_num [lucasU, fields_ne.1, fields_ne.2]

private theorem terms_eq : lucasU testParams_eq 2 = 4 ∧
    lucasU testParams_eq 3 = 13 ∧ lucasU testParams_eq 4 = 40 := by
  norm_num [lucasU, fields_eq.1, fields_eq.2]

private theorem no_return_ne (m : ℕ) (hm : m = 2 ∨ m = 4) (r : ℕ)
    (hr : 0 < r) (hlt : r < 3) :
    ¬ ((m : ℤ) ∣ lucasU testParams_ne r ∧
      (m : ℤ) ∣ lucasU testParams_ne (r + 1) - 1) := by
  have hcases : r = 1 ∨ r = 2 := by omega
  rcases hm with rfl | rfl <;> rcases hcases with rfl | rfl <;>
    norm_num [lucasU_one, terms_ne.1]

private theorem period_ne (m : ℕ) (hm : m = 2 ∨ m = 4) :
    lucasUPeriod testParams_ne m = 3 := by
  have hpos := (lucasUPeriod_isPeriod_of_secondOrder testParams_ne m
    (by rcases hm with rfl | rfl <;> decide)
    (by rw [fields_ne.2]; exact isCoprime_one_right)
    _ (lucasU_add_two testParams_ne)).1
  have hle : lucasUPeriod testParams_ne m ≤ 3 := by
    apply Nat.le_of_dvd (by decide : 0 < 3)
    apply (lucasUPeriod_dvd_iff testParams_ne m 3).mpr
    rw [terms_ne.2.1, terms_ne.2.2.1]
    rcases hm with rfl | rfl <;> decide
  have hnot : ¬ lucasUPeriod testParams_ne m < 3 := by
    intro hlt
    exact no_return_ne m hm _ hpos hlt
      ((lucasUPeriod_dvd_iff testParams_ne m _).mp dvd_rfl)
  omega

private theorem no_return_three (r : ℕ) (hr : 0 < r) (hlt : r < 4) :
    ¬ ((3 : ℤ) ∣ lucasU testParams_ne r ∧
      (3 : ℤ) ∣ lucasU testParams_ne (r + 1) - 1) := by
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with rfl | rfl | rfl <;>
    norm_num [lucasU_one, terms_ne.1, terms_ne.2.1]

private theorem period_three : lucasUPeriod testParams_ne 3 = 4 := by
  have hpos := (lucasUPeriod_isPeriod_of_secondOrder testParams_ne 3 (by decide)
    (by rw [fields_ne.2]; exact isCoprime_one_right)
    _ (lucasU_add_two testParams_ne)).1
  have hle : lucasUPeriod testParams_ne 3 ≤ 4 := by
    apply Nat.le_of_dvd (by decide : 0 < 4)
    apply (lucasUPeriod_dvd_iff testParams_ne 3 4).mpr
    rw [terms_ne.2.2.1, terms_ne.2.2.2]
    decide
  have hnot : ¬ lucasUPeriod testParams_ne 3 < 4 := by
    intro hlt
    exact no_return_three _ hpos hlt
      ((lucasUPeriod_dvd_iff testParams_ne 3 _).mp dvd_rfl)
  omega

private theorem no_return_eq (m : ℕ) (hm : m = 2 ∨ m = 4) (r : ℕ)
    (hr : 0 < r) (hlt : r < 2) :
    ¬ ((m : ℤ) ∣ lucasU testParams_eq r ∧
      (m : ℤ) ∣ lucasU testParams_eq (r + 1) - 1) := by
  have : r = 1 := by omega
  subst r
  rcases hm with rfl | rfl <;> norm_num [lucasU_one]

private theorem period_eq (m : ℕ) (hm : m = 2 ∨ m = 4) :
    lucasUPeriod testParams_eq m = 2 := by
  have hcop : IsCoprime (m : ℤ) testParams_eq.q := by
    rw [fields_eq.2]
    rcases hm with rfl | rfl
    · exact ⟨-1, 1, by decide⟩
    · exact ⟨1, -1, by decide⟩
  have hpos := (lucasUPeriod_isPeriod_of_secondOrder testParams_eq m
    (by rcases hm with rfl | rfl <;> decide) hcop
    _ (lucasU_add_two testParams_eq)).1
  have hle : lucasUPeriod testParams_eq m ≤ 2 := by
    apply Nat.le_of_dvd (by decide : 0 < 2)
    apply (lucasUPeriod_dvd_iff testParams_eq m 2).mpr
    rw [terms_eq.1, terms_eq.2.1]
    rcases hm with rfl | rfl <;> decide
  have hnot : ¬ lucasUPeriod testParams_eq m < 2 := by
    intro hlt
    exact no_return_eq m hm _ hpos hlt
      ((lucasUPeriod_dvd_iff testParams_eq m _).mp dvd_rfl)
  omega

private theorem orbit_ne : (lucasUPeriod testParams_ne)^[1] 2 = 3 ∧
    (lucasUPeriod testParams_ne)^[2] 2 = 4 ∧
    (lucasUPeriod testParams_ne)^[3] 2 = 3 := by
  norm_num [Function.iterate_succ_apply', period_ne 2 (Or.inl rfl), period_three,
    period_ne 4 (Or.inr rfl)]

private theorem closes_ne : LucasPeriodOrbitCloses testParams_ne 2 2 := by
  refine ⟨⟨1, by decide, orbit_ne.2.2.trans orbit_ne.1.symm⟩, ?_⟩
  intro i _
  rw [fields_ne.2]
  exact isCoprime_one_right

private theorem index_ne : lucasPeriodOrbitIndex testParams_ne 2 = 2 := by
  apply le_antisymm (Nat.sInf_le closes_ne)
  have hk : LucasPeriodOrbitCloses testParams_ne 2 (lucasPeriodOrbitIndex testParams_ne 2) :=
    by
      change sInf {k | LucasPeriodOrbitCloses testParams_ne 2 k} ∈
        {k | LucasPeriodOrbitCloses testParams_ne 2 k}
      exact Nat.sInf_mem ⟨2, closes_ne⟩
  change 2 ≤ lucasPeriodOrbitIndex testParams_ne 2
  generalize lucasPeriodOrbitIndex testParams_ne 2 = k at hk ⊢
  by_contra h
  have hcases : k = 0 ∨ k = 1 := by omega
  obtain ⟨j, hj, heq⟩ := hk.1
  rcases hcases with rfl | rfl
  · have : j = 0 := by omega
    subst j
    simp [period_ne 2 (Or.inl rfl)] at heq
  · have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [orbit_ne.2.1, period_ne 2 (Or.inl rfl)] at heq

private theorem lcm_ne : lucasPeriodOrbitLcm testParams_ne 2 = 12 := by
  unfold lucasPeriodOrbitLcm
  rw [index_ne]
  norm_num [Finset.range_add_one, Finset.lcm_insert, orbit_ne.1, orbit_ne.2.1,
    period_ne 2 (Or.inl rfl)]
  decide

/-- The orbit `2 → 3 → 4 → 3` yields the least period-set multiple `12`. -/
theorem orbitLcm_isLeast_ne :
    IsLeast {x | 2 ∣ x ∧ x ∈ lucasPeriodSet testParams_ne} 12 := by
  simpa only [lcm_ne] using
    (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm testParams_ne 2 (by decide)).1
      ⟨2, closes_ne⟩

/-- Part B gives integral averages at the concrete least multiple `12`. -/
theorem avg_of_coprime_ne :
    IsLeast {x | 2 ∣ x ∧ x ∈ lucasAverageSet testParams_ne} 12 ∧
      lucasAllAveragesIntegral testParams_ne 12 := by
  apply (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm testParams_ne 2 (by decide)).2
    12 orbitLcm_isLeast_ne
  left
  rw [fields_ne.1, fields_ne.2]
  exact ⟨by decide, by simpa using (isCoprime_one_right : IsCoprime (12 : ℤ) 1)⟩

private theorem orbit_eq : (lucasUPeriod testParams_eq)^[1] 4 = 2 ∧
    (lucasUPeriod testParams_eq)^[2] 4 = 2 := by
  norm_num [Function.iterate_succ_apply', period_eq 4 (Or.inr rfl),
    period_eq 2 (Or.inl rfl)]

private theorem closes_eq : LucasPeriodOrbitCloses testParams_eq 4 1 := by
  refine ⟨⟨1, by decide, orbit_eq.2.trans orbit_eq.1.symm⟩, ?_⟩
  intro i hi
  have hcases : i = 0 ∨ i = 1 := by omega
  rw [fields_eq.2]
  rcases hcases with rfl | rfl
  · exact ⟨1, -1, by norm_num⟩
  · rw [orbit_eq.1]
    exact ⟨-1, 1, by decide⟩

private theorem index_eq : lucasPeriodOrbitIndex testParams_eq 4 = 1 := by
  apply le_antisymm (Nat.sInf_le closes_eq)
  have hk : LucasPeriodOrbitCloses testParams_eq 4 (lucasPeriodOrbitIndex testParams_eq 4) :=
    by
      change sInf {k | LucasPeriodOrbitCloses testParams_eq 4 k} ∈
        {k | LucasPeriodOrbitCloses testParams_eq 4 k}
      exact Nat.sInf_mem ⟨1, closes_eq⟩
  change 1 ≤ lucasPeriodOrbitIndex testParams_eq 4
  generalize lucasPeriodOrbitIndex testParams_eq 4 = k at hk ⊢
  by_contra h
  have : k = 0 := by omega
  subst k
  obtain ⟨j, hj, heq⟩ := hk.1
  have : j = 0 := by omega
  subst j
  simp [period_eq 4 (Or.inr rfl)] at heq

private theorem lcm_eq : lucasPeriodOrbitLcm testParams_eq 4 = 4 := by
  unfold lucasPeriodOrbitLcm
  rw [index_eq]
  norm_num [Finset.range_add_one, Finset.lcm_insert, orbit_eq.1,
    period_eq 4 (Or.inr rfl)]
  decide

/-- The orbit `4 → 2 → 2` yields the least period-set multiple `4`. -/
theorem orbitLcm_isLeast_eq :
    IsLeast {x | 4 ∣ x ∧ x ∈ lucasPeriodSet testParams_eq} 4 := by
  simpa only [lcm_eq] using
    (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm testParams_eq 4 (by decide)).1
      ⟨1, closes_eq⟩

private theorem sum_eq : (∑ i ∈ Finset.Icc 1 4, lucasU testParams_eq i) = 58 := by
  norm_num [Finset.sum_Icc_succ_top, terms_eq.1, terms_eq.2.1, terms_eq.2.2,
    lucasU_one]

/-- Without coprimality to `Q - 1`, the least multiple `4` has nonintegral Lucas average. -/
theorem coprimality_matters_eq : ¬ IsCoprime (4 : ℤ) (testParams_eq.q - 1) ∧
    4 ∉ lucasAverageSet testParams_eq ∧ ¬ lucasAllAveragesIntegral testParams_eq 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fields_eq.2]
    decide
  · intro h
    have hdvd := h.2
    rw [sum_eq] at hdvd
    norm_num at hdvd
  · intro h
    have hdvd := h _ (lucasU_add_two testParams_eq)
    rw [sum_eq] at hdvd
    norm_num at hdvd

private theorem periodSet_coprime_sub_one (params : LucasSequenceParams) (c : ℕ)
    (hc : c ∈ lucasPeriodSet params) (hcop : IsCoprime (c : ℤ) (params.q - 1)) :
    c = 1 := by
  classical
  by_contra hc1
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime hc1
  let : Fact p.Prime := ⟨hp⟩
  have hpc : (p : ℤ) ∣ (c : ℤ) := by exact_mod_cast Nat.minFac_dvd c
  obtain ⟨hzero, hone⟩ := (lucasUPeriod_dvd_iff params c c).mp hc.2.2
  have hu0 : (lucasU params c : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hpc.trans hzero)
  have hu1 : (lucasU params (c + 1) : ZMod p) = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hpc.trans hone)
    push_cast at h
    exact sub_eq_zero.mp h
  have hpow : (params.q : ZMod p) ^ c = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (lucasU_cassini params c)
    push_cast at h
    simpa only [hu0, hu1, one_pow, zero_mul, sub_zero] using h.symm
  have hfin : IsOfFinOrder (params.q : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨c, hc.1, hpow⟩
  obtain ⟨u, hu⟩ := hfin.isUnit
  have hupow : u ^ c = 1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, hu, Units.val_one] using hpow
  have hcard : Fintype.card (ZMod p)ˣ < p := by
    have hstrict : Fintype.card (ZMod p)ˣ < Fintype.card (ZMod p) := by
      apply Fintype.card_lt_of_injective_not_surjective
        (fun u : (ZMod p)ˣ => (u : ZMod p)) Units.val_injective
      intro hsurj
      obtain ⟨v, hv⟩ := hsurj 0
      exact v.ne_zero hv
    simpa only [ZMod.card] using hstrict
  have horder : 0 < orderOf u := orderOf_pos u
  have hlt : orderOf u < c.minFac := lt_of_le_of_lt orderOf_le_card_univ hcard
  have hcoporder := Nat.coprime_of_lt_minFac (Nat.ne_of_gt horder) hlt
  have horder1 : orderOf u = 1 :=
    hcoporder.symm.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hupow)
  have hq : (params.q : ZMod p) = 1 := by
    rw [← hu, (orderOf_eq_one_iff.mp horder1)]
    rfl
  have hpd : (p : ℤ) ∣ params.q - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact sub_eq_zero.mpr hq
  have hpunit : IsUnit (p : ℤ) :=
    (hcop.of_isCoprime_of_dvd_left hpc).isUnit_of_dvd hpd
  have hp1 : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hpunit
  exact hp.ne_one hp1

/-- The zero-coefficient branch forces both the modulus and least multiple to be `1`. -/
theorem zero_branch_forces_one (params : LucasSequenceParams) (n c : ℕ)
    (hc : IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c)
    (hcond : params.p - params.q - 1 = 0 ∧ IsCoprime (c : ℤ) (params.q - 1)) :
    n = 1 ∧ c = 1 := by
  have hc1 := periodSet_coprime_sub_one params c hc.1.2 hcond.2
  subst c
  exact ⟨Nat.dvd_one.mp hc.1.1, rfl⟩

private theorem period_one : lucasUPeriod testParams_eq 1 = 1 := by
  have hdvd : lucasUPeriod testParams_eq 1 ∣ 1 :=
    (lucasUPeriod_dvd_iff testParams_eq 1 1).mpr ⟨one_dvd _, one_dvd _⟩
  exact Nat.dvd_one.mp hdvd

private theorem closes_one : LucasPeriodOrbitCloses testParams_eq 1 0 := by
  refine ⟨⟨0, by decide, ?_⟩, ?_⟩
  · simpa using period_one
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using (isCoprime_one_left : IsCoprime (1 : ℤ) testParams_eq.q)

private theorem lcm_one : lucasPeriodOrbitLcm testParams_eq 1 = 1 := by
  have hi : lucasPeriodOrbitIndex testParams_eq 1 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le closes_one)
  norm_num [lucasPeriodOrbitLcm, hi, Finset.range_add_one, Finset.lcm_insert]

/-- The zero-coefficient branch of Part B holds at the concrete least multiple `1`. -/
theorem avg_of_coprime_eq :
    IsLeast {x | 1 ∣ x ∧ x ∈ lucasAverageSet testParams_eq} 1 ∧
      lucasAllAveragesIntegral testParams_eq 1 := by
  have hc : IsLeast {x | 1 ∣ x ∧ x ∈ lucasPeriodSet testParams_eq} 1 := by
    simpa only [lcm_one] using
      (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm testParams_eq 1 (by decide)).1
        ⟨0, closes_one⟩
  apply (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm testParams_eq 1 (by decide)).2 1 hc
  right
  rw [fields_eq.1, fields_eq.2]
  exact ⟨by decide, isCoprime_one_left⟩

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm
