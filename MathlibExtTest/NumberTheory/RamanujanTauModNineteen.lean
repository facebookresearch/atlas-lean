/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand
import MathlibExt.NumberTheory.RamanujanTauModNineteen

open MetaMathlibExt

/-- Only `r = 0` has `P(r) = 0`. -/
private theorem ramanujanTauModNineteenTest_eq_zero {r : ℤ} (h : pentagonal r = 0) : r = 0 :=
  pentagonal_injective (h.trans (by simp [pentagonal_def]))

/-- `19 P(r) ≤ 19` only for `r = 0` and `r = 1`. -/
private theorem ramanujanTauModNineteenTest_eq_zero_or_one {r : ℤ}
    (h : 19 * pentagonal r ≤ 19) : r = 0 ∨ r = 1 := by
  have h₂ := two_mul_natCast_pentagonal r
  have h' : (pentagonal r : ℤ) ≤ 1 := by exact_mod_cast (by omega : pentagonal r ≤ 1)
  rcases (by omega : r ≤ -1 ∨ r = 0 ∨ r = 1 ∨ 2 ≤ r) with hr | hr | hr | hr
  · nlinarith
  · exact Or.inl hr
  · exact Or.inr hr
  · nlinarith

/-- `19 P(r) ≤ 38` only for `r = -1`, `r = 0` and `r = 1`. -/
private theorem ramanujanTauModNineteenTest_mem {r : ℤ}
    (h : 19 * pentagonal r ≤ 38) : r ∈ ({-1, 0, 1} : Finset ℤ) := by
  have h₂ := two_mul_natCast_pentagonal r
  have h' : (pentagonal r : ℤ) ≤ 2 := by exact_mod_cast (by omega : pentagonal r ≤ 2)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (by omega : r ≤ -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ 2 ≤ r) with hr | hr | hr | hr | hr
  · nlinarith
  · exact Or.inl hr
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hr)
  · nlinarith

-- At n = 1 only r = 0 contributes: τ(2) ≡ τ_5(2) (mod 19), that is -24 ≡ -5. The printed form,
-- with τ_5(1) = 1 in place of τ_5(2), fails here.
example : generalizedTau 24 2 ≡ generalizedTau 5 2 [ZMOD 19] := by
  have h := ramanujanTau_succ_modEq_pentagonal_tau_five 1 one_pos
  rw [Finset.sum_eq_single_of_mem (0 : ℤ) (by simp) fun r _ hr => ite_eq_right fun h' =>
    hr (ramanujanTauModNineteenTest_eq_zero (by omega))] at h
  simpa [pentagonal_def] using h

-- At n = 19 the term r = 1 enters with 19 P(1) = n, and contributes -τ_5(1) = -1.
example : generalizedTau 24 20 ≡ generalizedTau 5 20 - 1 [ZMOD 19] := by
  have h := ramanujanTau_succ_modEq_pentagonal_tau_five 19 (by norm_num)
  rw [Finset.sum_eq_add_of_mem (0 : ℤ) 1 (by simp) (by simp) (by norm_num)
      fun r _ hr => ite_eq_right fun h' =>
        ((ramanujanTauModNineteenTest_eq_zero_or_one h').elim hr.1 hr.2).elim] at h
  simpa [pentagonal_def, generalizedTau_one, sub_eq_add_neg] using h

-- At n = 38 the negative index r = -1 enters, with P(-1) = 2 and sign (-1)^(-1) = -1.
example : generalizedTau 24 39 ≡ generalizedTau 5 39 - generalizedTau 5 20 - 1 [ZMOD 19] := by
  have h := ramanujanTau_succ_modEq_pentagonal_tau_five 38 (by norm_num)
  rw [← Finset.sum_subset (s₁ := {-1, 0, 1})
      (by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> simp)
      fun r _ hr => ite_eq_right fun h' => hr (ramanujanTauModNineteenTest_mem h')] at h
  simpa [pentagonal_def, generalizedTau_one, sub_eq_add_neg, add_comm, add_left_comm] using h

-- At n = 1, only r = 0 contributes. The two linear coefficients are -24 and -11.
example : generalizedTau 24 2 ≡
    ∑ r ∈ Finset.Icc (-1 : ℤ) 1,
      if 13 * pentagonal r ≤ 1 then
        (r.negOnePow : ℤ) * generalizedTau 11 (1 - 13 * pentagonal r + 1)
      else 0 [ZMOD 13] := by
  have hEuler : PowerSeries.coeff 1 (PowerSeries.pentagonalSeries ℤ) = -1 := by
    simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 1
  have hlinear (k : ℕ) : generalizedTau k (1 + 1) = -(k : ℤ) := by
    rw [generalizedTau_natCast, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one_pow,
      hEuler, constantCoeff_pentagonalSeries_int]
    simp
  rw [show generalizedTau 24 2 = -24 from hlinear 24,
    show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
  norm_num [pentagonal_def, show generalizedTau 11 2 = -11 from hlinear 11, Int.ModEq]

open PowerSeries

-- Verify the coefficient tables from E (E^k)' = k E' E^k, over the integers.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_fourteen : generalizedTau 24 14 = 401856 ∧ generalizedTau 11 14 = 1210 := by
  let E := pentagonalSeries ℤ
  let c (xs : List ℤ) (i : ℕ) := xs[i]?.getD 0
  let e : List ℤ := [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0]
  have hE (i : ℕ) (hi : i ≤ 13) : coeff i E = c e i := by
    rw [show E = expand 1 one_ne_zero E by rw [expand_one_apply],
      coeff_expand_pentagonalSeries 1 one_ne_zero hi]
    simp only [one_mul, Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
      Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
    interval_cases i <;> decide +kernel
  have certify (k : ℕ) (hk : 0 < k) (a : List ℤ) (hzero : c a 0 = 1)
      (hrec : ∀ t < 13,
        (∑ i ∈ Finset.range t, c a (i + 1) * ((i + 1 : ℕ) : ℤ) * c e (t - i)) +
          c a (t + 1) * ((t + 1 : ℕ) : ℤ) =
        k * ∑ i ∈ Finset.range (t + 1), c e (i + 1) * ((i + 1 : ℕ) : ℤ) * c a (t - i)) :
      ∀ n ≤ 13, coeff n (E ^ k) = c a n := by
    let F := E ^ k
    have hderiv : derivative F * E = (k : ℤ⟦X⟧) * (derivative E * F) := by
      dsimp only [F]
      rw [derivative_pow, ← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk.ne')]
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    intro n hn
    change coeff n F = c a n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [hzero, coeff_zero_eq_constantCoeff_apply]
        simp [F, E, constantCoeff_pentagonalSeries_int]
      | succ t =>
        have h := congrArg (coeff t) hderiv
        rw [coeff_natCast_mul, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (derivative F) * coeff j E),
          coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (derivative E) * coeff j F)] at h
        simp_rw [coeff_derivative] at h
        rw [Finset.sum_range_succ, Nat.sub_self, hE 0 (by decide)] at h
        have hl : (∑ i ∈ Finset.range t, coeff (i + 1) F * ((i + 1 : ℕ) : ℤ) *
              coeff (t - i) E) =
            ∑ i ∈ Finset.range t, c a (i + 1) * ((i + 1 : ℕ) : ℤ) * c e (t - i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [ih _ (by omega) (by omega), hE _ (by omega)]
        have hr : (∑ i ∈ Finset.range (t + 1), coeff (i + 1) E * ((i + 1 : ℕ) : ℤ) *
              coeff (t - i) F) =
            ∑ i ∈ Finset.range (t + 1), c e (i + 1) * ((i + 1 : ℕ) : ℤ) * c a (t - i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [ih _ (by omega) (by omega), hE _ (by omega)]
        have hc : c e 0 = 1 := by decide
        have htable := hrec t (by omega)
        push_cast at hl hr htable
        rw [hc, mul_one, hl, hr, ← htable] at h
        have hcancel := add_left_cancel h
        apply mul_right_cancel₀ (by positivity : ((t + 1 : ℕ) : ℤ) ≠ 0)
        simpa only [Nat.cast_add, Nat.cast_one] using hcancel
  constructor
  · change generalizedTau ((24 : ℕ) : ℤ) (13 + 1) = 401856
    rw [generalizedTau_natCast, coeff_succ_X_mul]
    let a : List ℤ := [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643,
      -115920, 534612, -370944, -577738, 401856]
    exact certify 24 (by decide) a (by decide) (by intro t ht; interval_cases t <;> decide +kernel)
      13 (by decide)
  · change generalizedTau ((11 : ℕ) : ℤ) (13 + 1) = 1210
    rw [generalizedTau_natCast, coeff_succ_X_mul]
    let a : List ℤ := [1, -11, 44, -55, -110, 374, -143, -462, 55, 495, 1287, -2069, -902, 1210]
    exact certify 11 (by decide) a (by decide) (by intro t ht; interval_cases t <;> decide +kernel)
      13 (by decide)

-- The r = 1 term contributes -τ₁₁(1) = -1 at the inclusive cutoff.
example : generalizedTau 24 14 ≡
    ∑ r ∈ Finset.Icc (-13 : ℤ) 13,
      if 13 * pentagonal r ≤ 13 then
        (r.negOnePow : ℤ) * generalizedTau 11 (13 - 13 * pentagonal r + 1)
      else 0 [ZMOD 13] := by
  have hindices : (Finset.Icc (-13 : ℤ) 13).filter (fun r => 13 * pentagonal r ≤ 13) = {0, 1} := by
    simp only [pentagonal_def]
    decide
  rw [← Finset.sum_filter, hindices, tau_fourteen.1]
  norm_num [pentagonal_def, generalizedTau_one, tau_fourteen.2, Int.ModEq]

-- Client at the first index where the term with r = 1 contributes.
example : generalizedTau 24 14 ≡
    ∑ r ∈ Finset.Icc (-13 : ℤ) 13,
      if 13 * pentagonal r ≤ 13 then
        (r.negOnePow : ℤ) * generalizedTau 11 (13 - 13 * pentagonal r + 1)
      else 0 [ZMOD 13] :=
  ramanujanTau_succ_modEq_pentagonal_tau_eleven 13 (by decide)

-- At n = 1 the contributing indices are (1, 0, 0, 0) and (0, 1, 0, 0), both negative.
-- The coefficient of X in E^24 is -24, from the constant and linear coefficients of E.
example : generalizedTau 24 2 ≡
    ∑ l ∈ Finset.Icc (-1 : ℤ) 1, ∑ m ∈ Finset.Icc (-1 : ℤ) 1,
      ∑ s ∈ Finset.Icc (-1 : ℤ) 1, ∑ r ∈ Finset.Icc (-1 : ℤ) 1,
        if pentagonal l + pentagonal m + 11 * pentagonal s + 11 * pentagonal r = 1 then
          ((l + m + s + r).negOnePow : ℤ)
        else 0 [ZMOD 11] := by
  have hEuler : coeff 1 (pentagonalSeries ℤ) = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 1
  have htau : generalizedTau 24 2 = -24 := by
    change generalizedTau ((24 : ℕ) : ℤ) (1 + 1) = -24
    rw [generalizedTau_natCast_succ, coeff_one_pow, hEuler,
      constantCoeff_pentagonalSeries_int]
    norm_num
  rw [htau, show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
  simp only [pentagonal_def]
  decide +kernel

-- At degree 11, the dilated pentagonal series has its first nonconstant term, with sign -1.
example : coeff 11 (expand 11 (by decide) (pentagonalSeries ℤ)) = -1 := by
  rw [← one_mul (expand 11 (by decide) (pentagonalSeries ℤ)),
    coeff_mul_expand_pentagonalSeries 1 11 (by decide) (show 11 ≤ 12 by decide)]
  simp only [coeff_one, Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
  decide +kernel

-- Client at the first degree that can see a dilated factor.
example : generalizedTau 24 12 ≡
    ∑ l ∈ Finset.Icc (-11 : ℤ) 11, ∑ m ∈ Finset.Icc (-11 : ℤ) 11,
      ∑ s ∈ Finset.Icc (-11 : ℤ) 11, ∑ r ∈ Finset.Icc (-11 : ℤ) 11,
        if pentagonal l + pentagonal m + 11 * pentagonal s + 11 * pentagonal r = 11 then
          ((l + m + s + r).negOnePow : ℤ)
        else 0 [ZMOD 11] :=
  ramanujanTau_succ_modEq_pentagonal_sum_eleven 11 (by decide)
