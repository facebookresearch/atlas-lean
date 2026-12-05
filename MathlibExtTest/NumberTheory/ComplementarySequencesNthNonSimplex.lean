/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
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

-- The first four 15-simplex numbers are 1, 16, 136 and 816. Within their gaps,
-- the first, fourth and 765th non-values have respectively 1, 1 and 3 excluded predecessors.
example : nthNonValue (fun j => (j + 15 - 1).choose 15) 1 = 2 ∧
    nthNonValue (fun j => (j + 15 - 1).choose 15) 4 = 5 ∧
    nthNonValue (fun j => (j + 15 - 1).choose 15) 765 = 768 := by
  let f (j : ℕ) := (j + 15 - 1).choose 15
  have hf : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro j
    change (j + 14).choose 15 < (j + 1 + 14).choose 15
    rw [show j + 1 + 14 = (j + 14) + 1 by omega,
      Nat.choose_succ_left (j + 14) 15 (by decide)]
    have h : 0 < (j + 14).choose (15 - 1) := Nat.choose_pos (by omega)
    omega
  have h0 : f 0 = 0 := by decide
  have h1 : nthNonValue f 1 = 1 + 1 := nthNonValue_of_gap hf h0 (t := 1) (by decide) (by decide)
  have h4 : nthNonValue f 4 = 4 + 1 := nthNonValue_of_gap hf h0 (t := 1) (by decide) (by decide)
  have h765 : nthNonValue f 765 = 765 + 3 :=
    nthNonValue_of_gap hf h0 (t := 3) (by decide) (by decide)
  exact ⟨h1, h4, h765⟩

-- The same three inputs exercise the first, third, and second branches, in that order.
example : (nthNonValue (fun j => (j + 15 - 1).choose 15) 1 : ℤ) = 2 ∧
    (nthNonValue (fun j => (j + 15 - 1).choose 15) 4 : ℤ) = 5 ∧
    (nthNonValue (fun j => (j + 15 - 1).choose 15) 765 : ℤ) = 768 := by
  have hR (n R : ℕ) (hl : R ^ 15 ≤ (15 : ℕ).factorial * n)
      (hu : (15 : ℕ).factorial * n < (R + 1) ^ 15) :
      Nat.nthRoot 15 ((15 : ℕ).factorial * n) = R := Nat.nthRoot_eq_of_le_of_lt hl hu
  have h1 := nthNonValue_simplex_le_fifteen 15 (by decide) (by decide) 1 (by decide)
  have h4 := nthNonValue_simplex_le_fifteen 15 (by decide) (by decide) 4 (by decide)
  have h765 := nthNonValue_simplex_le_fifteen 15 (by decide) (by decide) 765 (by decide)
  rw [hR 1 6 (by decide) (by decide)] at h1
  rw [hR 4 7 (by decide) (by decide)] at h4
  rw [hR 765 10 (by decide) (by decide)] at h765
  simp only [Nat.choose_eq_descFactorial_div_factorial] at h1 h4 h765 ⊢
  exact ⟨h1.trans (by decide), h4.trans (by decide), h765.trans (by decide)⟩
