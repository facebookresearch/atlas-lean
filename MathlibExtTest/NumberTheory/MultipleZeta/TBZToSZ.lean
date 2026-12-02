/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultipleZeta.TBZToSZ

open Finset MetaMathlibExt PowerSeries

-- Only the index m = 1 can contribute to degree one of either singleton.
private theorem cutoff_two : Ioo 0 (2 : ℕ) = {1} := by decide

example : coeff 1 (tbzQMZV [none]) = 1 := by
  rw [coeff_tbzQMZV_eq_coeff_partial [none] (by simp) (by decide)]
  simp [tbzLetter_none, qMZVPartial_cons, qMZVPartial_nil, cutoff_two,
    coeff_succ_X_mul, constantCoeff_inv]

example : coeff 1 ((tbzToSZ [none]).sum fun v c => c • szQMZV v) = 1 := by
  simp [tbzToSZ_bar, coeff_one_szQMZV_singleton_one]

example : coeff 1 (tbzQMZV [some 2]) = 1 := by
  rw [coeff_tbzQMZV_eq_coeff_partial [some 2] (by simp) (by decide)]
  simp [tbzLetter_some, qMZVPartial_cons, qMZVPartial_nil, cutoff_two,
    coeff_succ_X_mul, constantCoeff_inv]

example : coeff 1 ((tbzToSZ [some 2]).sum fun v c => c • szQMZV v) = 1 := by
  have h₂ : coeff 1 (szQMZV [2]) = 0 := by
    rw [coeff_szQMZV_eq_coeff_partial, szQMZVPartial_cons]
    simp [cutoff_two, szQMZVPartial_nil, mul_pow, coeff_X_pow_mul']
  change coeff 1 (Finsupp.linearCombination ℚ szQMZV (tbzToSZ [some 2])) = 1
  simp [tbzToSZ_cons_some, tbzToSZ_nil, h₂, coeff_one_szQMZV_singleton_one]

example : coeff 0 (tbzQMZV []) = 1 := by simp [tbzQMZV_nil]

example : coeff 0 ((tbzToSZ []).sum fun v c => c • szQMZV v) = 1 := by
  simp [tbzToSZ_nil, szQMZV_nil]

example : tbzQMZV [none, some 1] = (tbzToSZ [none, some 1]).sum fun v c => c • szQMZV v :=
  tbzQMZV_eq_sum_szQMZV_tbzToSZ _ (by simp) (by decide)
