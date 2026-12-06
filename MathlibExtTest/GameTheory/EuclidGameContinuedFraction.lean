/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EuclidGameContinuedFraction

/-!
# Tests for continued fractions and optimal Euclid play

The prepending rule and the swap symmetry give the Smith remoteness of every position in row 3
of the Calkin–Wilf tree, left to right $1, 2, 3, 3, 3, 3, 2, 1$, as in Figure 7 of Jones and
Ohlinger. The continued fraction $[1, 1, 2] = 5/3$ lies in row $3$ and in no other row, and
$[0, 1, 2] = 2/3$, with a leading $0$, lies in row $2$. Instances of each clause of Proposition
6.6: $[1, 1, 2] = 5/3$ has remoteness $3$, the index of its row; $[1, 1, 3] = 7/4$ lies in row
$4$ with remoteness below $4$; $[1, 2, 2] = 7/5$ has remoteness $4$, the index of its row; and
$[1, 2, 1, 2] = 11/8$ lies in row $5$ with remoteness below $5$.
-/

namespace MetaMathlibExt

local notation "R" => euclidRemoteness

private theorem r_one_one : R (1, 1) = 0 :=
  SpragueGrundy.smithRemoteness_of_moves_eq_empty euclidGame (1, 1)
    (show euclidMoves (1, 1) = ∅ by simp [euclidMoves])

private theorem r_two_one : R (2, 1) = 1 := by
  have h := euclidRemoteness_mul_add (a := 1) (b := 1) (c := 1) (by decide) le_rfl le_rfl
  rwa [r_one_one, ite_eq_left (Or.inl rfl)] at h

private theorem r_three_two : R (3, 2) = 2 := by
  have h := euclidRemoteness_mul_add (a := 2) (b := 1) (c := 1) (by decide) (by decide) le_rfl
  rwa [r_two_one, ite_eq_left (Or.inl rfl)] at h

-- From the even remoteness 0 of (1, 1), prepending 3 adds one.
private theorem r_four_one : R (4, 1) = 1 := by
  have h := euclidRemoteness_mul_add (a := 1) (b := 1) (c := 3) (by decide) le_rfl (by decide)
  rwa [r_one_one, ite_eq_left (Or.inr ⟨0, rfl⟩)] at h

private theorem r_three_one : R (3, 1) = 1 := by
  have h := euclidRemoteness_mul_add (a := 1) (b := 1) (c := 2) (by decide) le_rfl (by decide)
  rwa [r_one_one, ite_eq_left (Or.inr ⟨0, rfl⟩)] at h

-- From the odd remoteness 1 of (2, 1), prepending 2 adds two.
private theorem r_five_two : R (5, 2) = 3 := by
  have h := euclidRemoteness_mul_add (a := 2) (b := 1) (c := 2) (by decide) (by decide)
    (by decide)
  rwa [r_two_one, ite_eq_right (by decide)] at h

example : R (4, 3) = 2 := by
  have h := euclidRemoteness_mul_add (a := 3) (b := 1) (c := 1) (by decide) (by decide) le_rfl
  rwa [r_three_one, ite_eq_left (Or.inl rfl)] at h

example : R (5, 3) = 3 := by
  have h := euclidRemoteness_mul_add (a := 3) (b := 2) (c := 1) (by decide) (by decide) le_rfl
  rwa [r_three_two, ite_eq_left (Or.inl rfl)] at h

-- Figure 7 of Jones and Ohlinger, row 3.
example : (calkinWilfRow 3).map R = [1, 2, 3, 3, 3, 3, 2, 1] := by
  have r43 : R (4, 3) = 2 := by
    have h := euclidRemoteness_mul_add (a := 3) (b := 1) (c := 1) (by decide) (by decide) le_rfl
    rwa [r_three_one, ite_eq_left (Or.inl rfl)] at h
  have r53 : R (5, 3) = 3 := by
    have h := euclidRemoteness_mul_add (a := 3) (b := 2) (c := 1) (by decide) (by decide) le_rfl
    rwa [r_three_two, ite_eq_left (Or.inl rfl)] at h
  rw [show calkinWilfRow 3 =
    [(1, 4), (4, 3), (3, 5), (5, 2), (2, 5), (5, 3), (3, 4), (4, 1)] by decide]
  simp only [List.map_cons, List.map_nil, euclidRemoteness_swap 4 1, euclidRemoteness_swap 5 3,
    euclidRemoteness_swap 5 2, euclidRemoteness_swap 4 3, r_four_one, r43, r_five_two, r53]

-- Swapping the entries keeps the row: (3, 5) lies in row 3 because (5, 3) does.
example : (3, 5) ∈ calkinWilfRow 3 :=
  swap_mem_calkinWilfRow_iff.mpr (by decide)

-- The continued fraction [1, 1, 2] = 5/3 lies in row 1 + 1 + 2 - 1 = 3 and in no other row.
example (k : ℕ)
    (hk : ((List.foldr (fun a x => (a : ℚ) + x⁻¹) 0 ([1, 1, 2] : List ℕ)).num.toNat,
      (List.foldr (fun a x => (a : ℚ) + x⁻¹) 0 ([1, 1, 2] : List ℕ)).den) ∈ calkinWilfRow k) :
    k = 3 :=
  eq_of_mem_calkinWilfRow hk
    (continued_fraction_mem_calkinWilfRow (by decide) (by decide))

-- A leading partial quotient 0: [0, 1, 2] = 2/3 lies in row 0 + 1 + 2 - 1 = 2.
example : ((List.foldr (fun a x => (a : ℚ) + x⁻¹) 0 ([0, 1, 2] : List ℕ)).num.toNat,
    (List.foldr (fun a x => (a : ℚ) + x⁻¹) 0 ([0, 1, 2] : List ℕ)).den) ∈ calkinWilfRow 2 :=
  continued_fraction_mem_calkinWilfRow (by decide) (by decide)

-- Proposition 6.6, first clause, with n = 3: [1, 1, 2] = 5/3 lies in row 3 with remoteness 3.
example : R (5, 3) = 3 := by
  have h := (continued_fraction_max_remoteness 3 0 3 (by decide)).1 (by decide +kernel)
  convert h using 2
  decide +kernel

-- Second clause with n = 3: [1, 1, 3] = 7/4 lies in row 4 with remoteness below 4.
example : R (7, 4) < 4 := by
  have h := (continued_fraction_max_remoteness 3 0 4 (by decide)).2.1 (by decide +kernel)
  convert h using 2
  decide +kernel

-- Proposition 6.6 with n = 3 and i = 1: [1, 2, 2] = 7/5 lies in row 4 with remoteness 4.
example : R (7, 5) = 4 := by
  have h := ((continued_fraction_max_remoteness 3 1 4 (by decide)).2.2 le_rfl le_rfl
    (by decide +kernel)).1 rfl
  convert h using 2
  decide +kernel

-- Proposition 6.6 with n = 4 and i = 1: [1, 2, 1, 2] = 11/8 lies in row 5 with remoteness
-- below 5, since i and n have opposite parity.
example : R (11, 8) < 5 := by
  have h := ((continued_fraction_max_remoteness 4 1 5 (by decide)).2.2 le_rfl (by decide)
    (by decide +kernel)).2 (by decide)
  convert h using 2
  decide +kernel

end MetaMathlibExt
