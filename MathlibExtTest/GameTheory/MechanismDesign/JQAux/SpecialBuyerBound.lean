/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQAux.SpecialBuyerBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Examples of the two bounds on the special buyer's mass

* **Lemma 11 bound.**
  - One bidder with `β = 8`, `r₀ = 4/5`, `F = 77/80` and `f = 1/160` meets items (c) and (d)
    and inequality (27). The theorem then gives `1/√3 < 4/5`.
  - Real inputs, not distribution values: `β = 8`, `r₀ = 2`, `F = 35/32` and `f = -1/128` meet
    all three hypotheses, although `F > 1` and `f < 0`.
  - The statement without inequality (27) is false: `β = 8`, `r₀ = 0`, `F = 7/8` and
    `f = 1/64` meet every other hypothesis, and `1/√3 < 0` fails.
* **Lemma 12 claim.**
  - One bidder with `r₀ = 1/2`, `a = 2` and `r = 1/2` meets the hypotheses. Directly, the
    receipt at `p = 10` is `15/14 > 1`.
  - The statement without `r₀ ≤ 1/√3` is false: `r₀ = 1` with no bidders meets every other
    hypothesis, and the receipt is `p/(p + 1) < 1` at every positive price, so no threshold
    exists.
  - A single evaluation above the endpoint: at `r₀ = 7/10`, `a = 9/5` and `r = 3/10` the receipt
    at `p = 100` is below `1`. So no threshold `P ≤ 100` works for this instance; this says
    nothing about larger thresholds.
* **Use.** The forms in which a proof about value laws applies the two results. -/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.JQAux

private lemma half_mem : (1 / 2 : ℝ) ∈ Icc 0 (1 / √3) := by
  refine ⟨by norm_num, one_div_le_one_div_of_le (by positivity) ?_⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

private lemma inv_sqrt_three_lt_seven_tenths : 1 / √3 < 7 / 10 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 : 0 < √3 := by positivity
  rw [div_lt_iff₀ h0]
  nlinarith

/-! ### Lemma 11 bound -/

example : 1 / √3 < 4 / 5 :=
  inv_sqrt_three_lt_of_critical (ι := Unit) (β := 8) (F := fun _ => 77 / 80)
    (f := fun _ => 1 / 160) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num)
    (by simp only [Finset.univ_unique, Finset.sum_singleton]; norm_num)
    (fun _ => by norm_num)

-- Real inputs, not distribution values: `F = 35/32 > 1` is no CDF value and `f = -1/128 < 0` is
-- no density, yet `β = 8`, `r₀ = 2` meet items (c) and (d) and inequality (27).
example :
    log (35 / 32 : ℝ) = log (1 - 1 / 8) + log (1 + 2 / 8) ∧
      (-1 / 128 : ℝ) / (35 / 32) = 1 / (8 - 1) + 1 / (8 + 2) - 2 / 8 ∧
      1 - 35 / 32 ≤ (8 - (1 + 2 : ℝ)) * (-1 / 128) ∧ (1 : ℝ) < 35 / 32 ∧ (-1 / 128 : ℝ) < 0 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

example : 1 / √3 < 2 :=
  inv_sqrt_three_lt_of_critical (ι := Unit) (β := 8) (F := fun _ => 35 / 32)
    (f := fun _ => -1 / 128) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num)
    (by simp only [Finset.univ_unique, Finset.sum_singleton]; norm_num)
    (fun _ => by norm_num)

-- The statement without inequality (27) is false: `β = 8`, `r₀ = 0`, `F = 7/8` and `f = 1/64`
-- meet every other hypothesis, and `1/√3 < 0` fails. Inequality (27) itself fails for this data.
example :
    ¬ ∀ (β r₀ : ℝ) (F f : Unit → ℝ), 1 < β → 0 ≤ r₀ → (∀ i, 0 < F i) →
      ∑ i, log (F i) = log (1 - 1 / β) + log (1 + r₀ / β) →
      ∑ i, f i / F i = 1 / (β - 1) + 1 / (β + r₀) - 2 / β → 1 / √3 < r₀ := by
  intro h
  have := h 8 0 (fun _ => 7 / 8) (fun _ => 1 / 64) (by norm_num) le_rfl (fun _ => by norm_num)
    (by simp only [Finset.univ_unique, Finset.sum_singleton]; norm_num)
    (by simp only [Finset.univ_unique, Finset.sum_singleton]; norm_num)
  exact absurd this (not_lt.2 (by positivity))

example : ¬ (1 - 7 / 8 : ℝ) ≤ (8 - (1 + 0)) * (1 / 64) := by norm_num

/-! ### Lemma 12 claim -/

example : ∃ P > (0 : ℝ), ∀ p ≥ P, 1 < p * (1 - p / (p + 1 / 2) * (1 - (1 / 2) / (p - 2))) := by
  obtain ⟨P, hP, h⟩ := exists_one_lt_receipt_of_le_inv_sqrt_three (ι := Unit)
    (a := fun _ => 2) (r := fun _ => 1 / 2) half_mem (fun _ => by norm_num)
    (fun _ => by norm_num) (by simp only [Finset.univ_unique, Finset.sum_singleton]; norm_num)
  refine ⟨P, hP, fun p hp => ?_⟩
  have := (h p hp).2
  simpa only [Finset.univ_unique, Finset.prod_singleton] using this

-- The same instance, computed directly at `p = 10`.
example : (10 : ℝ) * (1 - 10 / (10 + 1 / 2) * (1 - (1 / 2) / (10 - 2))) = 15 / 14 := by
  norm_num

-- The statement without `r₀ ≤ 1/√3` is false: `r₀ = 1` with no bidders meets every other
-- hypothesis, and the receipt is `p/(p + 1) < 1` at every positive price.
example :
    ¬ ∀ (r₀ : ℝ) (a r : Empty → ℝ), 0 ≤ r₀ → (∀ i, 1 + r₀ < a i) → (∀ i, 0 < r i) →
      r₀ + ∑ i, r i = 1 → ∃ P > 0, ∀ p ≥ P, (∀ i, a i + r i < p) ∧
        1 < p * (1 - p / (p + r₀) * ∏ i, (1 - r i / (p - a i))) := by
  intro h
  obtain ⟨P, hP, hbig⟩ := h 1 Empty.elim Empty.elim zero_le_one (fun i => i.elim)
    (fun i => i.elim) (by simp)
  have h1 := (hbig P le_rfl).2
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
  have hP1 : P + 1 ≠ 0 := by linarith
  have e : P * (1 - P / (P + 1)) = P / (P + 1) := by
    field_simp
    ring
  rw [e, lt_div_iff₀ (by linarith)] at h1
  linarith

example : ¬ (1 : ℝ) ≤ 1 / √3 := by
  have := inv_sqrt_three_lt_seven_tenths
  linarith

-- A single evaluation above the endpoint: at `r₀ = 7/10 > 1/√3`, `a = 9/5 > 1 + r₀` and
-- `r = 3/10` the receipt at `p = 100` is below `1`. So no threshold `P ≤ 100` works for this
-- instance; this says nothing about larger thresholds.
example :
    ¬ ∃ P ≤ (100 : ℝ), ∀ p ≥ P, 1 < p * (1 - p / (p + 7 / 10) * (1 - (3 / 10) / (p - 9 / 5))) := by
  rintro ⟨P, hP, h⟩
  have := h 100 hP
  norm_num at this

example : 1 / √3 < 7 / 10 := inv_sqrt_three_lt_seven_tenths

/-! ### Use -/

-- A proof by contradiction from `r₀ ≤ 1/√3`, as at the end of Lemma 11.
example {ι : Type*} [Fintype ι] {β r₀ : ℝ} (hβ : 1 < β) (hr₀ : 0 ≤ r₀) {u : ι → ℝ → ℝ}
    {a b : ι → ℝ} (hF : ∀ i, 0 < u i β)
    (hc : ∑ i, log (u i β) = log (1 - 1 / β) + log (1 + r₀ / β))
    (hd : ∑ i, b i / (β - a i) ^ 2 / u i β = 1 / (β - 1) + 1 / (β + r₀) - 2 / β)
    (h27 : ∀ i, 1 - u i β ≤ (β - (1 + r₀)) * (b i / (β - a i) ^ 2)) :
    (1 : ℝ) / Real.sqrt 3 < r₀ := by
  by_contra hcon
  push Not at hcon
  exact absurd (inv_sqrt_three_lt_of_critical (F := fun i => u i β)
    (f := fun i => b i / (β - a i) ^ 2) hβ hr₀ hF hc hd h27) (not_lt.2 hcon)

-- A large price from `r₀ ≤ 1/√3`, as in Lemma 12.
example {ι : Type*} [Fintype ι] {r₀ : ℝ} {a r : ι → ℝ} (hr₀ : 0 ≤ r₀)
    (hcon : r₀ ≤ (1 : ℝ) / Real.sqrt 3) (ha : ∀ i, 1 + r₀ < a i) (hr : ∀ i, 0 < r i)
    (hsum : r₀ + ∑ i, r i = 1) :
    ∃ P > 0, ∀ p ≥ P, (∀ i, a i + r i < p) ∧
      1 < p * (1 - p / (p + r₀) * ∏ i, (1 - r i / (p - a i))) := by
  have hr₀S : r₀ ∈ Icc 0 ((1 : ℝ) / Real.sqrt 3) := ⟨hr₀, hcon⟩
  obtain ⟨P, hP, hbig⟩ := exists_one_lt_receipt_of_le_inv_sqrt_three hr₀S ha hr hsum
  exact ⟨P, hP, hbig⟩

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQAux.inv_sqrt_three_lt_of_critical' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_sqrt_three_lt_of_critical

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQAux.exists_one_lt_receipt_of_le_inv_sqrt_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_one_lt_receipt_of_le_inv_sqrt_three
