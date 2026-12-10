/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SequentialHolimDyadicArithmetic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-!
# An alternating integer tuple outside the doubling-difference image

The tuple which is one in even coordinates and zero in odd coordinates
is not a tuple `xₙ−2xₙ₊₁` of integers. Complementing a proposed preimage
reduces this to the existing alternating dyadic arithmetic theorem.
Three times the tuple is the actual difference of the tuple alternating
between −1 and −2. Partial sums provide compatible finite residues.
-/

@[expose] public section

open scoped BigOperators

namespace IntAlternatingDoubling

def v (n : ℕ) : ℤ := if n % 2 = 0 then 1 else 0
def z (n : ℕ) : ℤ := if n % 2 = 0 then -1 else -2
def w (n : ℕ) : ℤ := -v (n + 1)
def partial (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n + 1), (2 : ℤ) ^ j * v j

@[simp] theorem v_even (n : ℕ) : v (2 * n) = 1 := by simp [v]
@[simp] theorem v_odd (n : ℕ) : v (2 * n + 1) = 0 := by simp [v]

theorem v_eq_one_sub_alternating (n : ℕ) :
    v n = 1 - SequentialHolimDyadicArithmetic.alternating n := by
  by_cases hn : n % 2 = 0
  · simp [v, SequentialHolimDyadicArithmetic.alternating, hn]
  · simp [v, SequentialHolimDyadicArithmetic.alternating, hn]

theorem v_add_next (n : ℕ) : v n + v (n + 1) = 1 := by
  by_cases hn : n % 2 = 0
  · have hs : (n + 1) % 2 ≠ 0 := by omega
    simp [v, hn, hs]
  · have hs : (n + 1) % 2 = 0 := by omega
    simp [v, hn, hs]

theorem z_difference (n : ℕ) : z n - 2 * z (n + 1) = 3 * v n := by
  by_cases hn : n % 2 = 0
  · have hs : (n + 1) % 2 ≠ 0 := by omega
    norm_num [z, v, hn, hs]
  · have hs : (n + 1) % 2 = 0 := by omega
    norm_num [z, v, hn, hs]

theorem w_sub_v (n : ℕ) : w n - v n = -1 := by
  have h := v_add_next n
  dsimp [w]
  omega

theorem partial_succ (n : ℕ) :
    partial (n + 1) = partial n + (2 : ℤ) ^ (n + 1) * v (n + 1) := by
  exact Finset.sum_range_succ _ (n + 1)

theorem partial_difference (n : ℕ) :
    partial n - partial (n + 1) = (2 : ℤ) ^ (n + 1) * w n := by
  rw [partial_succ]
  dsimp [w]
  ring

/-- The public dyadic non-preimage theorem also controls the complementary tuple. -/
theorem no_difference_preimage :
    ¬ ∃ x : ℕ → ℤ, ∀ n : ℕ, x n - 2 * x (n + 1) = v n := by
  rintro ⟨x, hx⟩
  apply SequentialHolimDyadicArithmetic.alternating_has_no_preimage
  refine ⟨fun n => -1 - x n, fun n => ?_⟩
  have h := hx n
  rw [v_eq_one_sub_alternating n] at h
  change (-1 - x n) - 2 * (-1 - x (n + 1)) =
    SequentialHolimDyadicArithmetic.alternating n
  omega

end IntAlternatingDoubling
