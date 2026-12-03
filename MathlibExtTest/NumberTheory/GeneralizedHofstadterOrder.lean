/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterIterateCounts
import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic

/-!
# Tests for generalized Hofstadter substitution words, prefix counts, and image lengths
-/

open MetaMathlibExt MetaMathlibExt.hofCount_one_succ_le

example (k : ℕ) : hofCount k (· = 1) 0 = 0 := by rw [hofCount_eq_card]; simp

-- The one-letter alphabet gives a prefix consisting entirely of ones.
example : hofPrefix 1 5 = [1, 1, 1, 1, 1] ∧ hofCount 1 (· = 1) 5 = 5 := by
  have hw (n : ℕ) : hofWord 1 n = 1 :=
    le_antisymm (letter_bounds le_rfl n).2 (letter_bounds le_rfl n).1
  have hp : hofPrefix 1 5 = [1, 1, 1, 1, 1] := by
    rw [hofPrefix_eq_map]
    calc
      _ = (List.range 5).map (fun _ => 1) := List.map_congr_left fun n _ => hw n
      _ = _ := by decide
  exact ⟨hp, by rw [hofCount_eq_countP, hp]; decide⟩

private theorem prefix_eight_two : hofPrefix 2 8 = [2, 1, 2, 2, 1, 2, 1, 2] :=
  (hofPrefix_eq_map 2 8).trans hofWord_small_values.1

private theorem prefix_eight_three : hofPrefix 3 8 = [3, 1, 2, 3, 3, 1, 3, 1] :=
  (hofPrefix_eq_map 3 8).trans hofWord_small_values.2.1

-- Extending the prefixes can turn a strict inequality into equality.
example : hofCount 3 (· = 1) 5 = 1 ∧ hofCount 2 (· = 1) 5 = 2 := by
  simp only [hofCount_eq_countP, ← take_hofPrefix (n := 8) (by decide : 5 ≤ 8),
    prefix_eight_two, prefix_eight_three]
  decide

example : hofCount 3 (· = 1) 8 = 3 ∧ hofCount 2 (· = 1) 8 = 3 := by
  simp only [hofCount_eq_countP, prefix_eight_two, prefix_eight_three]
  decide

example (n : ℕ) : hofCount 3 (· = 1) n ≤ hofCount 2 (· = 1) n :=
  hofCount_one_succ_le (by decide : 1 ≤ 2) n

-- Two substitutions already distinguish the one-letter and two-letter alphabets.
private theorem hofL_one_iterate_two : (hofL 1)^[2] 1 = 4 := by
  have h := (hofL_iterate_basic (k := 1) le_rfl 2).2.2.2.2.1 (by decide)
  have h₁ := (hofL_iterate_basic (k := 1) le_rfl 1).2.2.2.1 le_rfl
  simpa only [show (2 : ℕ) - 1 = 1 by decide, h₁] using h

example : (hofL 2)^[2] 1 = 3 ∧ (hofL 1)^[2] 1 = 4 :=
  ⟨(hofL_iterate_basic (k := 2) (by decide) 2).2.2.2.1 le_rfl, hofL_one_iterate_two⟩

-- Equality can persist for a nonempty prefix and a positive iterate.
example : (hofL 3)^[2] 1 = 3 ∧ (hofL 2)^[2] 1 = 3 :=
  ⟨(hofL_iterate_basic (k := 3) (by decide) 2).2.2.2.1 (by decide),
    (hofL_iterate_basic (k := 2) (by decide) 2).2.2.2.1 le_rfl⟩

example (j n : ℕ) : (hofL 3)^[j] n ≤ (hofL 2)^[j] n :=
  hofL_iterate_succ_le (by decide : 1 ≤ 2) j n

-- At the smallest positive boundary, the top letter itself is repeated.
example : (hofTauList 1)^[1] [1] = [1, 1] :=
  (hofTauList_iterate_self (k := 1) le_rfl 1).1 le_rfl

-- At the common endpoint the zero iterate supplies the final letter.
example {k : ℕ} (hk : 1 ≤ k) :
    (hofTauList k)^[k] [k] = (hofTauList k)^[k - 1] [k] ++ [k] := by
  simpa using (hofTauList_iterate_self hk k).2 le_rfl

-- Beyond the endpoint, the order of the two earlier words matters.
example : (hofTauList 3)^[4] [3] = [3, 1, 2, 3, 3, 1] :=
  by
    rw [(hofTauList_iterate_self (k := 3) (by decide) 4).2 (by decide)]
    change (hofTauList 3)^[3] [3] ++ (hofTauList 3)^[1] [3] = _
    rw [(hofTauList_iterate_self (k := 3) (by decide) 3).1 (by decide),
      (hofTauList_iterate_self (k := 3) (by decide) 1).1 (by decide)]
    decide

-- The zero iterate brackets each positive threshold between consecutive naturals.
example (m : ℕ) (hm : 1 ≤ m) : ∃! n : ℕ, 1 ≤ n ∧ n - 1 < m ∧ m ≤ n := by
  simpa only [Function.iterate_zero, id_eq] using
    existsUnique_hofL_iterate_bracket (k := 2) (by decide) hm 0

-- The first bracket includes its upper endpoint, 4.
example (n : ℕ) (hn : 1 ≤ n ∧ (hofL 1)^[2] (n - 1) < 4 ∧ 4 ≤ (hofL 1)^[2] n) : n = 1 :=
  (existsUnique_hofL_iterate_bracket (k := 1) le_rfl (by decide : 1 ≤ 4) 2).unique hn (by
    simp [(hofL_iterate_basic (k := 1) le_rfl 2).2.1, hofL_one_iterate_two])

-- The next bracket excludes 4 and contains 5.
example (n : ℕ) (hn : 1 ≤ n ∧ (hofL 1)^[2] (n - 1) < 5 ∧ 5 ≤ (hofL 1)^[2] n) : n = 2 :=
  (existsUnique_hofL_iterate_bracket (k := 1) le_rfl (by decide : 1 ≤ 5) 2).unique hn (by
    have h := (hofL_iterate_basic (k := 1) le_rfl 2).2.2.2.2.2.1
    have hlo : 4 < (hofL 1)^[2] 2 := hofL_one_iterate_two ▸ h (by decide : 1 < 2)
    exact ⟨by decide, hofL_one_iterate_two ▸ (by decide : 4 < 5), hlo⟩)

private theorem f_three_at {n : ℕ} (hn : n < 11) :
    hofstadterF 3 n = [0, 1, 1, 2, 3, 4, 4, 5, 5, 6, 7][n] := by
  have h := congrArg (fun w : List ℕ => w[n]?) hofstadterF_small_values.2
  rw [List.getElem?_eq_getElem (by simpa using hn),
    List.getElem?_eq_getElem (by simpa using hn)] at h
  exact Option.some.inj (by simpa only [List.getElem_map, List.getElem_range] using h)

-- The letter 2 has increments 1 then 0; the next top letter increments at depth 2.
example : hofWord 3 2 = 2 ∧
    (hofstadterF 3)^[1] 3 = (hofstadterF 3)^[1] 2 + 1 ∧
    (hofstadterF 3)^[2] 3 = (hofstadterF 3)^[2] 2 ∧
    hofWord 3 3 = 3 ∧ (hofstadterF 3)^[2] 4 = (hofstadterF 3)^[2] 3 + 1 := by
  have hw : hofWord 3 2 = 2 ∧ hofWord 3 3 = 3 := by
    have h := congrArg (fun l : List ℕ => (l[2]?, l[3]?))
      ((hofPrefix_eq_map 3 8).symm.trans prefix_eight_three)
    simp only [List.getElem?_map, List.getElem?_range (by decide : 2 < 8),
      List.getElem?_range (by decide : 3 < 8), Option.map_some, Prod.mk.injEq] at h
    exact ⟨Option.some.inj h.1, Option.some.inj h.2⟩
  have h₁ : hofstadterF 3 1 = 1 := f_three_at (by decide)
  have h₂ : hofstadterF 3 2 = 1 := f_three_at (by decide)
  have h₃ : hofstadterF 3 3 = 2 := f_three_at (by decide)
  have h₄ : hofstadterF 3 4 = 3 := f_three_at (by decide)
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h₁, h₂, h₃, h₄]
  exact ⟨hw.1, by decide, by decide, hw.2, by decide⟩

-- When k = 1 the only letter is the top letter, detected by the zero iterate.
example : hofWord 1 0 = 1 ∧ (hofstadterF 1)^[0] 1 = (hofstadterF 1)^[0] 0 + 1 := by
  obtain ⟨hl, hu⟩ := letter_bounds (k := 1) le_rfl 0
  exact ⟨le_antisymm hu hl, by rw [Function.iterate_zero_apply, Function.iterate_zero_apply]⟩

example (h : (hofstadterF 3)^[2] 4 = (hofstadterF 3)^[2] 3 + 1) : hofWord 3 3 = 3 :=
  (hofWord_eq_iff_hofstadterF_iterate_diff (k := 3) (by decide) 3).2.mpr h

-- At n = 5, the two iterates give 3 and 4. The five-letter prefix 31233 has
-- three top letters and four letters greater than 1.
example : (hofstadterF 3)^[2] 5 = 3 ∧ hofCount 3 (· = 3) 5 = 3 ∧
    (hofstadterF 3)^[1] 5 = 4 ∧ hofCount 3 (1 < ·) 5 = 4 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    f_three_at (by decide : 5 < 11), hofCount_eq_countP,
    ← take_hofPrefix (n := 8) (by decide : 5 ≤ 8), prefix_eight_three]
  refine ⟨?_, by decide, by decide, by decide⟩
  change hofstadterF 3 4 = 3
  rw [f_three_at (by decide : 4 < 11)]
  decide

-- The shift by one includes the next 1 (position 5) in the prefix of length 6.
example : (hofstadterF 3)^[3] 5 = 2 ∧ hofCount 3 (· = 1) (5 + 1) = 2 := by
  constructor
  · rw [Function.iterate_succ_apply, f_three_at (by decide : 5 < 11)]
    change (hofstadterF 3)^[2] 4 = 2
    rw [Function.iterate_succ_apply, f_three_at (by decide : 4 < 11)]
    change hofstadterF 3 3 = 2
    rw [f_three_at (by decide : 3 < 11)]
    decide
  · rw [hofCount_eq_countP, ← take_hofPrefix (n := 8) (by decide : 5 + 1 ≤ 8), prefix_eight_three]
    decide

-- The two-letter prefix has no 2, so the shifted count at n = 0 vanishes.
example : hofCount 3 (· = 2) 2 = 0 ∧ (hofstadterF 3)^[4] 0 = 0 := by
  rw [hofCount_eq_countP, ← take_hofPrefix (n := 8) (by decide : 2 ≤ 8), prefix_eight_three,
    Function.iterate_fixed (hofstadterF_zero 3)]
  decide

example : (hofstadterF 3)^[3] 5 = hofCount 3 (· = 1) 6 :=
  (hofstadterF_iterate_eq_hofCount (k := 3) (by decide) 5).2.2 1 le_rfl (by decide)
