/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterGaloisInsertion

open MetaMathlibExt

private theorem f_two_at (n : ℕ) (hn : n < 11) :
    some (hofstadterF 2 n) = ([0, 1, 1, 2, 3, 3, 4, 4, 5, 6, 6] : List ℕ)[n]? := by
  simpa only [List.getElem?_map, List.getElem?_range hn, Option.map_some] using
    congrArg (fun l : List ℕ => l[n]?) hofstadterF_small_values.1

private theorem l_two_twice_one : (hofL 2)^[2] 1 = 3 := by
  have h₁ : hofstadterF 2 1 = 1 := Option.some.inj (f_two_at 1 (by decide))
  have h₂ : hofstadterF 2 2 = 1 := Option.some.inj (f_two_at 2 (by decide))
  have hL₁ : hofL 2 1 = 2 := by
    simpa only [show (2 : ℕ) - 1 = 1 by decide, Function.iterate_one, h₁] using
      (hofL_eq_add_hofCount (by decide : 1 ≤ 2) 1).2
  rw [Function.iterate_succ_apply, Function.iterate_one, hL₁]
  simpa only [show (2 : ℕ) - 1 = 1 by decide, Function.iterate_one, h₂] using
    (hofL_eq_add_hofCount (by decide : 1 ≤ 2) 2).2

private theorem f_two_twice_three : (hofstadterF 2)^[2] 3 = 1 := by
  have h₃ : hofstadterF 2 3 = 2 := Option.some.inj (f_two_at 3 (by decide))
  have h₂ : hofstadterF 2 2 = 1 := Option.some.inj (f_two_at 2 (by decide))
  rw [Function.iterate_succ_apply, Function.iterate_one, h₃, h₂]

-- Independently check the right end of the fibre and the first point past it.
example (n : ℕ) : (hofstadterF 2)^[2] n ≤ 1 ↔ n ≤ (hofL 2)^[2] 1 := by
  have h₄ : hofstadterF 2 4 = 3 := Option.some.inj (f_two_at 4 (by decide))
  have h₃ : hofstadterF 2 3 = 2 := Option.some.inj (f_two_at 3 (by decide))
  have hnext : (hofstadterF 2)^[2] 4 = 2 := by
    rw [Function.iterate_succ_apply, Function.iterate_one, h₄, h₃]
  obtain ⟨_, _, _, _, _, _, hmono, _, _⟩ := hofstadterF_iterate_basic (k := 2) (j := 2)
    (by decide) (by decide)
  rw [l_two_twice_one]
  constructor
  · intro hn
    by_contra! h
    have hle := hmono (show 4 ≤ n by omega)
    omega
  · intro hn
    exact (hmono hn).trans_eq f_two_twice_three

example : (hofstadterF 2)^[2] ((hofL 2)^[2] 1) = 1 := by
  rw [l_two_twice_one, f_two_twice_three]

-- Client check at the identity iterate and at zero.
example : (hofstadterF 1)^[0] ((hofL 1)^[0] 0) = 0 :=
  (hofstadterF_hofL_galoisInsertion (k := 1) le_rfl 0).2 0

private theorem f_three_at (n : ℕ) (hn : n < 11) :
    some (hofstadterF 3 n) = ([0, 1, 1, 2, 3, 4, 4, 5, 5, 6, 7] : List ℕ)[n]? := by
  simpa only [List.getElem?_map, List.getElem?_range hn, Option.map_some] using
    congrArg (fun l : List ℕ => l[n]?) hofstadterF_small_values.2

private theorem l_values_at_four_five :
    hofL 2 4 = 7 ∧ hofL 3 4 = 6 ∧ hofL 2 5 = 8 ∧ hofL 3 5 = 8 := by
  have hf24 : hofstadterF 2 4 = 3 := Option.some.inj (f_two_at 4 (by decide))
  have hf25 : hofstadterF 2 5 = 3 := Option.some.inj (f_two_at 5 (by decide))
  have hf33 : hofstadterF 3 3 = 2 := Option.some.inj (f_three_at 3 (by decide))
  have hf34 : hofstadterF 3 4 = 3 := Option.some.inj (f_three_at 4 (by decide))
  have hf35 : hofstadterF 3 5 = 4 := Option.some.inj (f_three_at 5 (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hofL_eq_add_hofCount (by decide : 1 ≤ 2) 4).2, Function.iterate_one, hf24]
  · rw [(hofL_eq_add_hofCount (by decide : 1 ≤ 3) 4).2,
      Function.iterate_succ_apply, Function.iterate_one, hf34, hf33]
  · rw [(hofL_eq_add_hofCount (by decide : 1 ≤ 2) 5).2, Function.iterate_one, hf25]
  · rw [(hofL_eq_add_hofCount (by decide : 1 ≤ 3) 5).2,
      Function.iterate_succ_apply, Function.iterate_one, hf35, hf34]

-- Check both function inequalities against the identity, independently of order duality.
example : (hofL 3)^[0] ≤ (hofL 2)^[1] ↔ (hofstadterF 2)^[1] ≤ (hofstadterF 3)^[0] := by
  apply iff_of_true
  · intro n
    simp only [Function.iterate_zero_apply, Function.iterate_one,
      (hofL_eq_add_hofCount (by decide : 1 ≤ 2) n).2]
    exact Nat.le_add_right _ _
  · intro n
    simp only [Function.iterate_zero_apply, Function.iterate_one]
    cases n with
    | zero => rw [hofstadterF_zero]
    | succ n =>
      rw [hofstadterF_eq 2 (Nat.succ_pos n)]
      exact Nat.sub_le _ _

-- Clauses (a) and (b), at the two different evaluation points 6 and 7.
example :
    (hofL 3 4 ≤ hofL 2 4 ↔ hofstadterF 2 (hofL 3 4) ≤ hofstadterF 3 (hofL 3 4)) ∧
    (hofL 3 4 < hofL 2 4 ↔ hofstadterF 2 (hofL 2 4) < hofstadterF 3 (hofL 2 4)) := by
  obtain ⟨hl24, hl34, _, _⟩ := l_values_at_four_five
  have hf26 : hofstadterF 2 6 = 4 := Option.some.inj (f_two_at 6 (by decide))
  have hf36 : hofstadterF 3 6 = 4 := Option.some.inj (f_three_at 6 (by decide))
  have hf27 : hofstadterF 2 7 = 4 := Option.some.inj (f_two_at 7 (by decide))
  have hf37 : hofstadterF 3 7 = 5 := Option.some.inj (f_three_at 7 (by decide))
  simp only [hl24, hl34, hf26, hf36, hf27, hf37]
  decide

-- Clause (c) for (k, k') = (3, 2), and (d) for the reverse pair. The printed
-- evaluation point for (d) gives equality instead of the required strict comparison.
example : hofL 3 (hofstadterF 3 7) ≤ hofL 2 (hofstadterF 3 7) ∧
    hofstadterF 2 7 < hofstadterF 3 7 ∧
    hofL 3 (hofstadterF 2 7) < hofL 2 (hofstadterF 2 7) ∧
    hofL 3 (hofstadterF 3 7) = hofL 2 (hofstadterF 3 7) := by
  obtain ⟨hl24, hl34, hl25, hl35⟩ := l_values_at_four_five
  have hf27 : hofstadterF 2 7 = 4 := Option.some.inj (f_two_at 7 (by decide))
  have hf37 : hofstadterF 3 7 = 5 := Option.some.inj (f_three_at 7 (by decide))
  simp only [hf27, hf37, hl24, hl34, hl25, hl35]
  decide

example : hofL 3 (hofstadterF 2 7) < hofL 2 (hofstadterF 2 7) := by
  have hf27 : hofstadterF 2 7 = 4 := Option.some.inj (f_two_at 7 (by decide))
  have hf37 : hofstadterF 3 7 = 5 := Option.some.inj (f_three_at 7 (by decide))
  have h := ((hofL_iterate_le_iff_hofstadterF_iterate_le
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) 1 1).2 7).2.2.2
  apply h
  simp only [Function.iterate_one, hf27, hf37]
  decide

end MathlibExtTest.NumberTheory.GeneralizedHofstadterGaloisInsertion
