/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Asymptotics.Lemmas
import MathlibExt.NumberTheory.GeneralizedHofstadterIterateCounts
import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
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

/-! ### Positive roots of the Hofstadter polynomials -/

-- At `k = 1` the equations are linear; both finite bounds are attained.
example :
    (1 / 2 : ℝ) ^ 1 + 1 / 2 - 1 = 0 ∧
      (2 : ℝ) ^ 1 - 2 ^ ((1 : ℕ) - 1) - 1 = 0 ∧
      1 + 1 / (1 : ℝ) = 2 ∧ (2 : ℝ) = 1 + 1 / Real.sqrt 1 ∧
      Real.sqrt 1 = (2 : ℝ) ^ ((1 : ℕ) - 1) ∧ (2 : ℝ) ^ ((1 : ℕ) - 1) = 1 := by
  norm_num

-- At `k = 2` the two positive quadratic roots verify both comparisons and all four bounds.
example :
    let a := (Real.sqrt 5 - 1) / 2
    let b := (1 + Real.sqrt 5) / 2
    a ^ 2 + a - 1 = 0 ∧ b ^ 2 - b ^ ((2 : ℕ) - 1) - 1 = 0 ∧
      (1 / 2 : ℝ) < a ∧ b < 2 ∧
      1 + 1 / (2 : ℝ) ≤ b ∧ b ≤ 1 + 1 / Real.sqrt 2 ∧
      Real.sqrt 2 ≤ b ^ ((2 : ℕ) - 1) ∧ b ^ ((2 : ℕ) - 1) ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h₁ := (Real.le_sqrt' (show (0 : ℝ) < 2 by norm_num)).2 (by norm_num : (2 : ℝ) ^ 2 ≤ 5)
  have h₂ := (Real.sqrt_lt' (show (0 : ℝ) < 7 / 3 by norm_num)).2
    (by norm_num : (5 : ℝ) < (7 / 3) ^ 2)
  have h₃ := (Real.sqrt_lt' (show (0 : ℝ) < 3 / 2 by norm_num)).2
    (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
  have h₄ := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)) h₃.le
  norm_num only [Nat.reduceSub, pow_one] at *
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

open Filter Topology Asymptotics in
-- Independently check that both first-order comparison functions approach `1`.
example : Tendsto (fun k : ℕ => 1 - Real.log k / k) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => 1 + Real.log k / k) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => Real.log k / (k : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
  exact ⟨by simpa using tendsto_const_nhds.sub h, by simpa using tendsto_const_nhds.add h⟩

open Filter Topology Asymptotics in
example (α β : ℕ → ℝ)
    (hα : ∀ k, 1 ≤ k → 0 < α k ∧ α k ^ k + α k - 1 = 0)
    (hβ : ∀ k, 1 ≤ k → 0 < β k ∧ β k ^ k - β k ^ (k - 1) - 1 = 0) :
    (fun k : ℕ => α k - (1 - Real.log k / k)) =o[atTop] (fun k : ℕ => Real.log k / k) ∧
      (fun k : ℕ => β k - (1 + Real.log k / k)) =o[atTop] (fun k : ℕ => Real.log k / k) :=
  (hofstadter_roots_monotone_asymptotics α β hα hβ).2.2.2.2.2
