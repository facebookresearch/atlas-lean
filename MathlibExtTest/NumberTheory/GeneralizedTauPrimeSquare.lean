/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedTauPrimeSquare

open MetaMathlibExt

-- At degree zero only (0, 0) contributes, so the shifted tau coefficient has residue one.
example (p : ℕ) (hp : p.Prime) (hodd : Odd p) : generalizedTau (p ^ 2 + 1) 1 ≡ 1 [ZMOD p] := by
  simpa [pentagonal_def] using generalizedTau_prime_sq_add_one_succ_modEq p hp hodd 0

-- At degree 18 for p = 3 only (0, -1) contributes, giving sign -1 from the dilated factor.
example : generalizedTau 10 19 ≡ -1 [ZMOD 3] := by
  have h := generalizedTau_prime_sq_add_one_succ_modEq 3 (by decide) (by decide) 18
  refine h.trans ?_
  simp only [Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
  decide

open PowerSeries

-- Independent computation at n = 1: only (r, s) = (1, 0) contributes.
example : generalizedTau 24 2 ≡
    ∑ r ∈ Finset.Icc (-1 : ℤ) 1, ∑ s ∈ Finset.Icc (-1 : ℤ) 1,
      if pentagonal r + 23 * pentagonal s = 1 then ((r + s).negOnePow : ℤ) else 0
    [ZMOD 23] := by
  have htau : generalizedTau 24 2 = -24 := by
    have hEuler : coeff 1 (pentagonalSeries ℤ) = -1 := by
      simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 1
    change generalizedTau ((24 : ℕ) : ℤ) (1 + 1) = -24
    rw [generalizedTau_natCast, coeff_succ_X_mul, coeff_one_pow, hEuler,
      constantCoeff_pentagonalSeries_int]
    norm_num
  rw [htau, show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide]
  norm_num [pentagonal_def, Int.ModEq]

-- Client at the first degree reached by a nonconstant term of the dilated series.
example : generalizedTau 24 24 ≡
    ∑ r ∈ Finset.Icc (-23 : ℤ) 23, ∑ s ∈ Finset.Icc (-23 : ℤ) 23,
      if pentagonal r + 23 * pentagonal s = 23 then ((r + s).negOnePow : ℤ) else 0
    [ZMOD 23] :=
  ramanujanTau_succ_modEq_pentagonal_sum_twentythree 23 (by decide)
