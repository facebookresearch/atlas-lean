/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1023BinomialFormHolds

/-!
# Tests for the binomial form of Erdős Problem 1023

The asymptotic theorem gives eventual lower and upper bounds within ten percent
of the middle binomial coefficient.

Source: Erdős Problems #1023, https://www.erdosproblems.com/1023;
Erdős Problems #447 (Kleitman [Kl71]), https://www.erdosproblems.com/447.
-/

open Filter
open MathlibExt.Combinatorics.ErdosProblem1023Wanted

namespace MathlibExtTest.Combinatorics.ErdosProblem1023BinomialFormHolds

private theorem eventually_ten_percent : ∀ᶠ n : ℕ in atTop,
    (9 / 10 : ℝ) * n.choose (n / 2) < F n ∧
      (F n : ℝ) < (11 / 10 : ℝ) * n.choose (n / 2) := by
  have hpos (n : ℕ) : (0 : ℝ) < n.choose (n / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun n => (hpos n).ne')).mp binomialForm_holds
  have hlo := (tendsto_order.mp hratio).1 (9 / 10) (by norm_num)
  have hhi := (tendsto_order.mp hratio).2 (11 / 10) (by norm_num)
  filter_upwards [hlo, hhi] with n hnlo hnhi
  exact ⟨(lt_div_iff₀ (hpos n)).mp hnlo, (div_lt_iff₀ (hpos n)).mp hnhi⟩

end MathlibExtTest.Combinatorics.ErdosProblem1023BinomialFormHolds
