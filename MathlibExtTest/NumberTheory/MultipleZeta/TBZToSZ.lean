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

private theorem coeff_one_tbz_bar : coeff 1 (tbzQMZV [none]) = 1 := by
  rw [coeff_tbzQMZV_eq_coeff_partial [none] (by simp) (by decide)]
  simp [tbzLetter_none, qMZVPartial_cons, qMZVPartial_nil, cutoff_two,
    coeff_succ_X_mul, constantCoeff_inv]

example : coeff 1 ((tbzToSZ [none]).sum fun v c => c • szQMZV v) = 1 := by
  simp [tbzToSZ_bar, coeff_one_szQMZV_singleton_one]

private theorem coeff_one_tbz_two : coeff 1 (tbzQMZV [some 2]) = 1 := by
  rw [coeff_tbzQMZV_eq_coeff_partial [some 2] (by simp) (by decide)]
  simp [tbzLetter_some, qMZVPartial_cons, qMZVPartial_nil, cutoff_two,
    coeff_succ_X_mul, constantCoeff_inv]

private theorem coeff_one_sz_two : coeff 1 (szQMZV [2]) = 0 := by
  rw [coeff_szQMZV_eq_coeff_partial, szQMZVPartial_cons]
  simp [cutoff_two, szQMZVPartial_nil, mul_pow, coeff_X_pow_mul']

example : coeff 1 ((tbzToSZ [some 2]).sum fun v c => c • szQMZV v) = 1 := by
  change coeff 1 (Finsupp.linearCombination ℚ szQMZV (tbzToSZ [some 2])) = 1
  simp [tbzToSZ_cons_some, tbzToSZ_nil, coeff_one_sz_two, coeff_one_szQMZV_singleton_one]

example : coeff 0 (tbzQMZV []) = 1 := by simp [tbzQMZV_nil]

example : coeff 0 ((tbzToSZ []).sum fun v c => c • szQMZV v) = 1 := by
  simp [tbzToSZ_nil, szQMZV_nil]

example : tbzQMZV [none, some 1] = (tbzToSZ [none, some 1]).sum fun v c => c • szQMZV v :=
  tbzQMZV_eq_sum_szQMZV_tbzToSZ _ (by simp) (by decide)

-- The empty index is the unit on both sides; [1] uses the one-letter barred word.
example : coeff 0 (szQMZV []) = 1 := by simp [szQMZV_nil]

example : szQMZV [1] = tbzQMZV [none] := by
  simpa [szToTBZ_one] using szQMZV_eq_sum_tbzQMZV_szToTBZ [1] (by simp)

-- Check the whole finitely supported translation, including the absence of extra words.
private theorem szToTBZ_two_expansion :
    szToTBZ [2] = Finsupp.single [some 2] 1 - Finsupp.single [none] 1 := by
  ext w
  cases w with
  | nil => simp [szToTBZ_cons_apply]
  | cons b v =>
    cases b with
    | none => cases v <;> simp [szToTBZ_cons_apply, szToTBZ_nil_apply]
    | some j =>
      by_cases hj : j = 2
      · subst j
        cases v <;> simp [szToTBZ_cons_apply, szToTBZ_nil_apply]
      · have hn : ¬(2 ≤ j ∧ j ≤ 2) := by omega
        simp [szToTBZ_cons_apply, hn, hj]

private theorem szToTBZ_one_zero_expansion :
    szToTBZ [1, 0] = Finsupp.single [none, some 1] 1 - Finsupp.single [none, none] 1 := by
  ext w
  cases w with
  | nil => simp [szToTBZ_cons_apply]
  | cons b v =>
    cases b with
    | some j =>
      have hn : ¬(2 ≤ j ∧ j ≤ 1) := by omega
      simp [szToTBZ_cons_apply, hn]
    | none =>
      cases v with
      | nil => simp [szToTBZ_cons_apply]
      | cons b v =>
        cases b with
        | none => cases v <;> simp [szToTBZ_cons_apply, szToTBZ_nil_apply]
        | some j =>
          by_cases hj : j = 1
          · subst j
            cases v <;> simp [szToTBZ_cons_apply, szToTBZ_nil_apply]
          · simp [szToTBZ_cons_apply, hj]

-- The leading terms of z₂ and the bar cancel in the actual translation of [2].
example : coeff 1 ((szToTBZ [2]).sum fun w c => c • tbzQMZV w) = coeff 1 (szQMZV [2]) := by
  change coeff 1 (Finsupp.linearCombination ℚ tbzQMZV (szToTBZ [2])) = _
  simp [szToTBZ_two_expansion, coeff_one_tbz_two, coeff_one_tbz_bar, coeff_one_sz_two]

private theorem cutoff_one : Ioo 0 (1 : ℕ) = ∅ := by decide
private theorem cutoff_three : Ioo 0 (3 : ℕ) = {1, 2} := by decide

-- At degree two there is just one contributing pair, (m₁,m₂) = (2,1).
-- The zero SZ tail contributes one; in the TBZ tail, the bar has zero constant term.
private theorem coeff_two_sz_one_zero : coeff 2 (szQMZV [1, 0]) = 1 := by
  rw [coeff_szQMZV_eq_coeff_partial, szQMZVPartial_cons]
  simp [cutoff_three, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), szQMZVPartial_cons,
    szQMZVPartial_nil, coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]

example : coeff 2 ((szToTBZ [1, 0]).sum fun w c => c • tbzQMZV w) = coeff 2 (szQMZV [1, 0]) := by
  change coeff 2 (Finsupp.linearCombination ℚ tbzQMZV (szToTBZ [1, 0])) = _
  simp only [szToTBZ_one_zero_expansion, map_sub, Finsupp.linearCombination_single, one_smul,
    coeff_two_sz_one_zero]
  rw [coeff_tbzQMZV_eq_coeff_partial [none, some 1] (by simp) (by decide),
    coeff_tbzQMZV_eq_coeff_partial [none, none] (by simp) (by decide)]
  simp [tbzLetter_some, tbzLetter_none, qMZVPartial_cons, qMZVPartial_nil, cutoff_three,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), cutoff_one, cutoff_two, mul_assoc,
    coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]

example : coeff 2 ((szToTBZ [1, 0]).sum fun w c => c • tbzQMZV w) = 1 := by
  rw [← szQMZV_eq_sum_tbzQMZV_szToTBZ [1, 0] (by simp), coeff_two_sz_one_zero]
