/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.DifferenceRounding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation

open MathlibExt.Analysis.Approximation

-- Reserve three quarters of a unit for the first coordinate. The other margin
-- may be at most one quarter, and equality is allowed.
example (t : ℝ) (ht : 0 ≤ t) :
    (∀ x : Bool → ℝ, ∃ z : Bool → ℤ, ∀ i j, (x i - x j) - ((z i : ℝ) - z j) ≤
      1 - (if i then 3 / 4 else t)) ↔ t ≤ 1 / 4 := by
  rw [difference_rounding_iff (fun i : Bool => if i then 3 / 4 else t)
    (by intro i; cases i; exact ht; norm_num)]
  norm_num [Fintype.sum_bool]
  constructor <;> intro h <;> linarith

-- Equal margins give one floor shift with a simultaneous two-sided guarantee.
example {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) :
    ∃ a, ∀ i j, |(x i - x j) - ((⌊x i - x a⌋ : ℝ) - ⌊x j - x a⌋)| ≤
      1 - 1 / (Fintype.card I : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hs : (∑ _i : I, 1 / (Fintype.card I : ℝ)) ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hn.ne']
  obtain ⟨a, ha⟩ := exists_weighted_rounding (fun _ : I => 1 / (Fintype.card I : ℝ))
    (fun _ => div_nonneg zero_le_one hn.le) hs x
  refine ⟨a, fun i j => ?_⟩
  have hi := ha i
  have hj := ha j
  have ni := Int.fract_nonneg (x i - x a)
  have nj := Int.fract_nonneg (x j - x a)
  unfold Int.fract at hi hj ni nj
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MathlibExtTest.Analysis.Approximation
