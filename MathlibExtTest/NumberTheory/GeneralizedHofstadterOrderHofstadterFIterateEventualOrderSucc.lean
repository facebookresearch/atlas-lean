/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventualOrderSucc

/-!
# Tests for eventual order of consecutive Hofstadter iterates

These corollaries combine the three unconditional comparisons at index two,
and exercise both the rational and integer hypotheses for each direction.
The integer lower bound is tested at index five with two additional iterates.
A concrete pair of roots also tests the comparison at index one.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 17 (`jis-2026-26.3.3-cor-17`).
-/

open Filter MetaMathlibExt

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventualOrderSucc

example {a b : ℝ} (ha : 0 < a ∧ a ^ 2 + a - 1 = 0)
    (hb : 0 < b ∧ b ^ 3 + b - 1 = 0) :
    ∀ᶠ n in atTop, hofstadterF 2 n < hofstadterF 3 n ∧
      (hofstadterF 3)^[3] n < (hofstadterF 2)^[2] n ∧
      (hofstadterF 3)^[4] n < (hofstadterF 2)^[3] n := by
  have h := hofstadterF_iterate_eventual_order_succ (by decide : 1 ≤ 2) ha hb
  filter_upwards [h.1, h.2.1, h.2.2.1] with n h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

example {a b : ℝ} (ha : 0 < a ∧ a ^ 2 + a - 1 = 0)
    (hb : 0 < b ∧ b ^ 3 + b - 1 = 0) :
    ∀ᶠ n in atTop, (hofstadterF 3)^[4] n < (hofstadterF 2)^[3] n := by
  have hlo : (1 : ℝ) / 2 ≤ a := by
    by_contra! h
    have hp := pow_le_pow_left₀ ha.1.le h.le 2
    norm_num at hp
    linarith [ha.2]
  exact (hofstadterF_iterate_eventual_order_succ (by decide : 1 ≤ 2) ha hb).2.2.2.1 1
    (Or.inl (by convert hlo using 1; norm_num))

example {a b : ℝ} (ha : 0 < a ∧ a ^ 5 + a - 1 = 0)
    (hb : 0 < b ∧ b ^ 6 + b - 1 = 0) :
    ∀ᶠ n in atTop, (hofstadterF 6)^[8] n < (hofstadterF 5)^[7] n := by
  exact (hofstadterF_iterate_eventual_order_succ (by decide : 1 ≤ 5) ha hb).2.2.2.1 2
    (Or.inr (by decide))

example {a b : ℝ} (ha : 0 < a ∧ a ^ 2 + a - 1 = 0)
    (hb : 0 < b ∧ b ^ 3 + b - 1 = 0) :
    ∀ᶠ n in atTop, (hofstadterF 2)^[5] n < (hofstadterF 3)^[6] n := by
  have hhi : b ≤ (3 : ℝ) / 4 := by
    by_contra! h
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h.le 3
    norm_num at hp
    linarith [hb.2]
  exact (hofstadterF_iterate_eventual_order_succ (by decide : 1 ≤ 2) ha hb).2.2.2.2 3
    (Or.inl (by convert hhi using 1; norm_num))

example {a b : ℝ} (ha : 0 < a ∧ a ^ 2 + a - 1 = 0)
    (hb : 0 < b ∧ b ^ 3 + b - 1 = 0) :
    ∀ᶠ n in atTop, (hofstadterF 2)^[6] n < (hofstadterF 3)^[7] n := by
  exact (hofstadterF_iterate_eventual_order_succ (by decide : 1 ≤ 2) ha hb).2.2.2.2 4
    (Or.inr (by decide))

example : ∀ᶠ n in atTop, (hofstadterF 2)^[3] n < (hofstadterF 1)^[2] n := by
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 5 - 1 := by
    have hn := Real.sqrt_nonneg 5
    nlinarith
  have hroots :
      (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ^ 1 + 1 / 2 - 1 = 0) ∧
      (0 < (Real.sqrt 5 - 1) / 2 ∧
        ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 - 1 = 0) := by
    constructor
    · norm_num
    · constructor
      · positivity
      · nlinarith
  exact (hofstadterF_iterate_eventual_order_succ (by decide : 1 ≤ 1)
    hroots.1 hroots.2).2.2.1

end MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventualOrderSucc
