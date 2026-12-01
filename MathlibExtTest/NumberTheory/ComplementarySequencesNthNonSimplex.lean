/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ComplementarySequencesNthNonSimplex

/-!
# Tests for the simplex complement formula
-/

open MetaMathlibExt

-- Count simplex numbers in finite intervals without using the root formula.
private theorem simplex_two_step (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    let f := fun j : ℕ => (j + k - 1).choose k
    let C := fun x : ℕ => ((Finset.Icc 1 x).filter (fun j => f j ≤ x)).card
    nthNonValue f n = n + C (n + C n) := by
  intro f C
  have h1 : 1 ≤ f 1 := by
    dsimp only [f]
    rw [show 1 + k - 1 = k by omega, Nat.choose_self]
  have hbound (j : ℕ) : j ≤ (j + k - 1).choose (k - 1) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [show j + 1 + k - 1 = (j + k - 1) + 1 by omega,
        Nat.choose_succ_left _ _ (by omega)]
      have hpos : 0 < (j + k - 1).choose (k - 1 - 1) := Nat.choose_pos (by omega)
      omega
  refine nthNonValue_eq_two_step f h1 (fun j _ => ?_) n hn
  dsimp only [f]
  rw [show j + 1 + k - 1 = (j + k - 1) + 1 by omega, Nat.choose_succ_left _ _ (by omega)]
  exact Nat.add_le_add_left (hbound j) _ |>.trans_eq (Nat.add_comm ..)

-- The triangular numbers start 1, 3, 6, 10, so the second and fourth non-values are 4 and 7.
-- In orders 3, 7 and 9 the first excluded values start with 1, then 4, 8 and 10 respectively.
example : nthNonValue (fun j => (j + 2 - 1).choose 2) 2 = 4 ∧
    nthNonValue (fun j => (j + 2 - 1).choose 2) 4 = 7 ∧
    nthNonValue (fun j => (j + 3 - 1).choose 3) 2 = 3 ∧
    nthNonValue (fun j => (j + 7 - 1).choose 7) 4 = 5 ∧
    nthNonValue (fun j => (j + 9 - 1).choose 9) 6 = 7 := by
  refine ⟨(simplex_two_step 2 (by decide) 2 (by decide)).trans (by decide),
    (simplex_two_step 2 (by decide) 4 (by decide)).trans (by decide),
    (simplex_two_step 3 (by decide) 2 (by decide)).trans (by decide),
    (simplex_two_step 7 (by decide) 4 (by decide)).trans (by decide),
    (simplex_two_step 9 (by decide) 6 (by decide)).trans (by decide)⟩

-- The API gives t + 1 at equality in the second comparison, t + 2 at equality in the
-- first comparison, and t at strict inequality in the second comparison.
example : (nthNonValue (fun j => (j + 2 - 1).choose 2) 2 : ℤ) = 4 ∧
    (nthNonValue (fun j => (j + 2 - 1).choose 2) 4 : ℤ) = 7 ∧
    (nthNonValue (fun j => (j + 3 - 1).choose 3) 2 : ℤ) = 3 ∧
    (nthNonValue (fun j => (j + 7 - 1).choose 7) 4 : ℤ) = 5 ∧
    (nthNonValue (fun j => (j + 9 - 1).choose 9) 6 : ℤ) = 7 := by
  exact ⟨(nthNonValue_simplex 2 (by decide) 2 (by decide)).trans (by decide),
    (nthNonValue_simplex 2 (by decide) 4 (by decide)).trans (by decide),
    (nthNonValue_simplex 3 (by decide) 2 (by decide)).trans (by decide),
    (nthNonValue_simplex 7 (by decide) 4 (by decide)).trans (by decide),
    (nthNonValue_simplex 9 (by decide) 6 (by decide)).trans (by decide)⟩
