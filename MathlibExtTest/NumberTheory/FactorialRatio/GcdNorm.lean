/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.GCD
import MathlibExt.NumberTheory.FactorialRatio.GcdNorm

open Multiset

example : gcdNorm (0 : Multiset ℤ) = 0 := by simp

example {a : ℤ} (ha : a ≠ 0) : gcdNorm {a} = 1 / 12 :=
  gcdNorm_singleton ha

example : gcdNorm ({1, -2} : Multiset ℤ) = 1 / 12 := by
  norm_num [gcdNorm, gcdCrossSum, Int.gcdRatio, Multiset.insert_eq_cons]

example : 1 / 12 ≤ gcdNorm ({1, -2} : Multiset ℤ) := by
  apply le_gcdNorm_of_card_eq_two (by decide)
  rw [noOppositePairs_pair]
  decide

example : gcdNorm (({1, -2} : Multiset ℤ).map ((-3 : ℤ) * ·)) = 1 / 12 :=
  (gcdNorm_smul (by decide) {1, -2}).trans (by
    norm_num [gcdNorm, gcdCrossSum, Int.gcdRatio, Multiset.insert_eq_cons])

example : Int.gcdRatio 6 (-4) = -1 / 6 := by
  norm_num [Int.gcdRatio]

example : gcdCrossSum ({1, 1} : Multiset ℤ) {-2} = -1 := by
  change gcdCrossSum ({1} + {1}) {-2} = -1
  rw [gcdCrossSum_add_left]
  norm_num [Int.gcdRatio]

example : gcdCrossSum ({2, 2} : Multiset ℤ) (({3, -6} : Multiset ℤ).map (-·)) = 1 / 3 := by
  rw [gcdCrossSum_map_neg_right]
  norm_num [gcdCrossSum, Int.gcdRatio, Multiset.insert_eq_cons]

example : ∃ n : Multiset ℤ, NoOppositePairs n ∧ gcdNorm n = 1 / 12 ∧ n.card % 2 = 1 ∧
    n ≤ ({2, -2, 3} : Multiset ℤ) ∧ n.sum = 3 := by
  have hzero : ∀ x ∈ ({2, -2, 3} : Multiset ℤ), x ≠ 0 := by
    intro x hx
    rintro rfl
    exact (by decide : (0 : ℤ) ∉ ({2, -2, 3} : Multiset ℤ)) hx
  obtain ⟨n, hnd, hnorm, hparity, hsub, hsum⟩ := exists_le_noOppositePairs_gcdNorm_eq _ hzero
  refine ⟨n, hnd, hnorm.trans ?_, hparity.trans (by decide), hsub, hsum.trans (by decide)⟩
  norm_num [gcdNorm, gcdCrossSum, Int.gcdRatio, Multiset.insert_eq_cons]

example : ¬ NoOppositePairs ({1, -1} : Multiset ℤ) := by
  rw [noOppositePairs_pair]
  decide

example : gcdNorm ({1, -1} : Multiset ℤ) < 1 / 12 := by
  norm_num [gcdNorm, gcdCrossSum, Int.gcdRatio, Multiset.insert_eq_cons]

-- A zero contributes zero to the quadratic form and violates `NoOppositePairs`.
example : gcdNorm ({0, 2} : Multiset ℤ) = 1 / 12 := by
  norm_num [gcdNorm, gcdCrossSum, Int.gcdRatio, Multiset.insert_eq_cons]

example : ¬ NoOppositePairs ({0, 2} : Multiset ℤ) := by
  rw [noOppositePairs_pair]
  decide

-- The bound also applies to repeated positive entries.
example : 1 / 12 ≤ gcdNorm ({6, 6} : Multiset ℤ) := by
  apply le_gcdNorm_of_card_eq_two (by decide)
  rw [noOppositePairs_pair]
  decide

-- The bound also applies to opposite-sign entries with a common factor greater than one.
example : 1 / 12 ≤ gcdNorm ({6, -12} : Multiset ℤ) := by
  apply le_gcdNorm_of_card_eq_two (by decide)
  rw [noOppositePairs_pair]
  decide

example : gcdNorm (({2} : Multiset ℤ) + {-2} + {3}) = 1 / 12 := by
  rw [gcdNorm_insert_pair, gcdNorm_singleton (by decide : (3 : ℤ) ≠ 0)]

example : gcdNorm (({1} : Multiset ℤ) + {-2}) + gcdNorm ({1} + {2}) = 1 / 3 := by
  change gcdNorm (({1} : Multiset ℤ) + {-2}) + gcdNorm ({1} + ({-2} : Multiset ℤ).map (-·)) = _
  rw [gcdNorm_add_sign_sum, gcdNorm_singleton (by decide : (1 : ℤ) ≠ 0),
    gcdNorm_singleton (by decide : (-2 : ℤ) ≠ 0)]
  norm_num

example : gcdNorm ({1, -2} : Multiset ℤ) = 1 / 12 :=
  gcdNorm_one_neg_two
