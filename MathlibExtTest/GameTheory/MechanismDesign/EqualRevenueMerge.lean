/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EqualRevenueMerge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Examples of merging buyers with linear revenue curves

* **Two buyers.** With masses `1` and `2` and price `2`, the two buyers refuse together with
  probability `2/3 · 1/2 = 1/3`, while one buyer with mass `3` refuses with probability `2/5`.
  The receipts are `4/3` and `6/5`.
* **Not the equal-revenue law.** The curve `1 - q` sells the price `2` with probability `1/3`, so
  its receipt there is `2/3`, not the receipt `1` of the classical equal-revenue law.
* **Empty and zero cases.** Both sides are `1`.
* **Controls.** With a negative mass the comparison fails: masses `1` and `-1/2` at price `1` give
  `1` against `2/3`. A zero-mass curve has every quantile at slope `0`, so at the threshold `0`
  its virtual quantile is `1`; the threshold must be positive. A curve with negative mass has
  positive slope and a positive virtual tail. -/

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-! ### Two buyers -/

example : ∏ i : Fin 2, (2 : ℝ) / (2 + ![1, 2] i) = 1 / 3 := by
  norm_num [Fin.prod_univ_two]

example : (2 : ℝ) / (2 + ∑ i : Fin 2, ![(1 : ℝ), 2] i) = 2 / 5 := by
  norm_num [Fin.sum_univ_two]

example : ∏ i : Fin 2, (2 : ℝ) / (2 + ![1, 2] i) ≤ 2 / (2 + ∑ i : Fin 2, ![(1 : ℝ), 2] i) :=
  prod_equalRevenue_le Finset.univ (fun i _ => by fin_cases i <;> norm_num) (by norm_num)

-- The receipt at price `2`: `4/3` from the two buyers, `6/5` from the merged buyer.
example : 2 * (1 - (2 : ℝ) / (2 + ∑ i : Fin 2, ![(1 : ℝ), 2] i)) = 6 / 5 ∧
    2 * (1 - ∏ i : Fin 2, (2 : ℝ) / (2 + ![1, 2] i)) = 4 / 3 := by
  constructor
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.prod_univ_two]

/-! ### Not the equal-revenue law -/

private lemma sellSet_oneSub_two : sellSet (fun q => (1 : ℝ) * (1 - q)) 2 = Icc 0 (1 / 3) := by
  ext q
  simp only [sellSet, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨h0, _⟩, h⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0, by linarith⟩, by linarith⟩

-- The curve `1 - q` sells `2` with probability `1/3`: the receipt is `2/3`, not `1`. It agrees
-- with the refusal factor `2 / (2 + 1)` of the comparison above.
example : 2 * sellQuantile (fun q => (1 : ℝ) * (1 - q)) 2 = 2 / 3 ∧
    2 * sellQuantile (fun q => (1 : ℝ) * (1 - q)) 2 ≠ 1 ∧
    1 - sellQuantile (fun q => (1 : ℝ) * (1 - q)) 2 = (2 : ℝ) / (2 + 1) := by
  rw [sellQuantile, sellSet_oneSub_two, csSup_Icc (by norm_num)]
  norm_num

/-! ### Empty and zero cases -/

-- Positive mass is necessary for strict inequality between today's receipt and the limiting mass.
example {b p : ℝ} (hb : 0 < b) (hp : 0 < p) : p * b / (p + b) < b := by
  rw [div_lt_iff₀ (add_pos hp hb)]
  nlinarith [mul_pos hb hb]

-- With zero mass the only selling quantile is zero at every positive price, so the receipt is zero.
example {p : ℝ} (hp : 0 < p) :
    p * sellQuantile (fun q : ℝ => (0 : ℝ) * (1 - q)) p = 0 := by
  have hs : sellSet (fun q : ℝ => (0 : ℝ) * (1 - q)) p = {0} := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_Icc, zero_mul, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hq, _⟩, h⟩
      by_contra hn
      exact (not_lt_of_ge h) (mul_pos hp (lt_of_le_of_ne hq (Ne.symm hn)))
    · rintro rfl
      norm_num
  rw [sellQuantile, hs, csSup_singleton, mul_zero]


example {p : ℝ} (hp : 0 < p) (b : ℕ → ℝ) :
    ∏ i ∈ (∅ : Finset ℕ), p / (p + b i) = 1 ∧ p / (p + ∑ i ∈ (∅ : Finset ℕ), b i) = 1 := by
  simp [hp.ne']

example {p : ℝ} (hp : 0 < p) (s : Finset ℕ) :
    ∏ _i ∈ s, p / (p + (0 : ℝ)) = 1 ∧ p / (p + ∑ _i ∈ s, (0 : ℝ)) = 1 := by
  simp [hp.ne']

/-! ### Controls -/

-- A negative mass breaks the comparison: `1 / (1 + 1) · 1 / (1 - 1/2) = 1 > 2/3`.
example : ¬ (∏ i : Fin 2, (1 : ℝ) / (1 + ![1, -1 / 2] i) ≤
    1 / (1 + ∑ i : Fin 2, ![(1 : ℝ), -1 / 2] i)) := by
  norm_num [Fin.prod_univ_two, Fin.sum_univ_two]

private lemma insert_zero_Ioo : insert (0 : ℝ) (Ioo 0 1) = Ico 0 1 := by
  ext u
  simp only [mem_insert_iff, mem_Ioo, mem_Ico]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · norm_num
    · exact ⟨h1.le, h2⟩
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, h2⟩

private lemma virtualQuantile_linear_of_le {c x : ℝ} (hx : x ≤ -c) :
    virtualQuantile (fun q => c * (1 - q)) x = 1 := by
  have : virtualSet (fun q => c * (1 - q)) x = Ioo 0 1 := by
    ext u
    simp only [virtualSet, mem_ofPred_eq, rightSlope_equalRevenue, and_iff_left_iff_imp]
    intro _; exact hx
  rw [virtualQuantile, this, insert_zero_Ioo, csSup_Ico (by norm_num)]

-- The threshold must be positive: at `x = 0` the zero-mass curve has virtual quantile `1`.
example : virtualQuantile (fun q => (0 : ℝ) * (1 - q)) 0 = 1 :=
  virtualQuantile_linear_of_le (by norm_num)

-- The mass must be nonnegative: `-(1 - q)` has slope `1`, so its virtual quantile at `1/2`
-- is `1`.
example : virtualQuantile (fun q => (-1 : ℝ) * (1 - q)) (1 / 2) = 1 :=
  virtualQuantile_linear_of_le (by norm_num)

-- The probability statement for a positive mass.
example : (virtualLaw (fun q => (3 : ℝ) * (1 - q))).real (Ici (1 / 2)) = 0 :=
  virtualLaw_real_Ici_equalRevenue (by norm_num) (by norm_num)

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.prod_equalRevenue_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prod_equalRevenue_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.virtualLaw_real_Ici_equalRevenue'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms virtualLaw_real_Ici_equalRevenue
