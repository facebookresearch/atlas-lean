/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.BDeuExpansion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the expansion bound on BDeu scores of SNP patterns

One parent instantiation with one case and one control (`q = 1`, `r = 2`, counts `1` and `1`),
prior equivalent sample size `α = 4`, and one added binary SNP (`v = 2`): the bound is
`1/4`, and the expansion that puts the case and the control in separate instantiations has
BDeu score `1/4`, so the bound is reached.
-/

@[expose] public section

set_option autoImplicit false

open WantedExt.Biology.BDeuPurityWanted
open WantedExt.Biology.BDeuExpansionWanted

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.BDeuExpansion

/-- The original counts: one case and one control in the single instantiation. -/
def counts : Fin 1 → Fin 2 → ℕ := fun _ _ => 1

/-- The expansion that separates the case from the control: instantiation `i` holds the
individual with disease state `i`. -/
def split : Fin 2 → Fin 2 → ℕ := fun i k => if i = k then 1 else 0

private theorem gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  norm_num

private theorem gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_two]
  norm_num

theorem split_sums : ∀ j k, ∑ l : Fin 2, split (finProdFinEquiv (j, l)) k = counts j k := by
  decide

/-- The bound for these counts is `1/4`. -/
theorem bound_eq :
    (∏ j : Fin 1, ∏ k : Fin 2, (Real.Gamma ((4 : ℝ) / ((1 * 2 : ℕ) : ℝ)) *
      Real.Gamma ((4 : ℝ) / ((2 * 1 * 2 : ℕ) : ℝ) + (counts j k : ℝ)) /
      (Real.Gamma ((4 : ℝ) / ((1 * 2 : ℕ) : ℝ) + (counts j k : ℝ)) *
        Real.Gamma ((4 : ℝ) / ((2 * 1 * 2 : ℕ) : ℝ))))) = 1 / 4 := by
  simp only [counts, Fin.prod_univ_one, Fin.prod_univ_two]
  norm_num [gamma_two, Real.Gamma_one, gamma_three]

/-- The bound allows the separating expansion a BDeu score of at most `1/4`. -/
example : bdeuLocalScore (q := 1 * 2) 4 (fun i => ∑ k, split i k) split ≤ 1 / 4 :=
  (bdeuLocalScore_expansion_le (q := 1) (r := 2) (v := 2) one_pos two_pos two_pos 4
    (by norm_num) counts split split_sums).trans_eq bound_eq

/-- The separating expansion reaches the bound: its BDeu score is `1/4`. -/
example : bdeuLocalScore 4 (fun i => ∑ k, split i k) split = 1 / 4 := by
  simp only [bdeuLocalScore, split, Fin.prod_univ_two, Fin.sum_univ_two]
  norm_num [gamma_two, Real.Gamma_one, gamma_three]

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.BDeuExpansion
