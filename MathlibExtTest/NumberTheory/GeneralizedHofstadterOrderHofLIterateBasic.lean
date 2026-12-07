/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic
import Mathlib.Tactic.NormNum

/-!
# Tests for basic properties of the Hofstadter image-length iterates

These examples check substitution lengths, the initial-value and recurrence boundary,
zero input, and strict growth of the iterates of `hofL`.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3
(arXiv:2410.00529; TeX source read for the definitions), Proposition 2.3.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic

open MetaMathlibExt

example : (hofL 2)^[2] 3 = 8 := by
  have h₃ : hofL 2 3 = 5 := by
    have h := congrArg (·[3]?) hofWord_small_values.2.2
    change ((List.range 6).map (hofL 2))[3]? = [0, 2, 3, 5, 7, 8][3]? at h
    simpa [List.getElem?_map, List.getElem?_range] using h
  have h₅ : hofL 2 5 = 8 := by
    have h := congrArg (·[5]?) hofWord_small_values.2.2
    change ((List.range 6).map (hofL 2))[5]? = [0, 2, 3, 5, 7, 8][5]? at h
    simpa [List.getElem?_map, List.getElem?_range] using h
  simpa [Function.iterate_succ_apply', h₃] using h₅

example (j : ℕ) : (hofL 3)^[j] 0 = 0 :=
  (hofL_iterate_basic (by decide : 1 ≤ 3) j).2.1

example : (hofL 2)^[2] 4 = (hofL 2)^[2] 3 + 3 := by
  have h := (hofL_iterate_basic (by decide : 1 ≤ 2) 2).2.2.1 3
  have hw : hofWord 2 3 = 2 := by
    have hw := congrArg (·[3]?) hofWord_small_values.1
    change ((List.range 8).map (hofWord 2))[3]? = [2, 1, 2, 2, 1, 2, 1, 2][3]? at hw
    simpa [List.getElem?_map, List.getElem?_range] using hw
  rw [hw, (hofTauList_iterate_self (by decide : 1 ≤ 2) 2).1 le_rfl] at h
  simpa using h

example : (hofL 3)^[3] 1 = 4 ∧
    (hofL 3)^[3] 1 = (hofL 3)^[2] 1 + (hofL 3)^[0] 1 := by
  obtain ⟨_, _, _, hsmall, hrec, _, _, _⟩ := hofL_iterate_basic (by decide : 1 ≤ 3) 3
  exact ⟨hsmall le_rfl, hrec le_rfl⟩

example : (hofL 1)^[4] 1 = 2 * (hofL 1)^[3] 1 := by
  obtain ⟨_, _, _, _, hrec, _, _, _⟩ := hofL_iterate_basic (by decide : 1 ≤ 1) 4
  have h := hrec (by decide)
  simp only [Nat.reduceSub] at h
  omega

example {m n : ℕ} (h : m < n) : (hofL 3)^[5] m < (hofL 3)^[5] n := by
  obtain ⟨_, _, _, _, _, hmono, _, _⟩ := hofL_iterate_basic (by decide : 1 ≤ 3) 5
  exact hmono h

example (n : ℕ) : (hofL 2)^[3] n = n ↔ n = 0 := by
  obtain ⟨_, _, _, _, _, _, hge, _⟩ := hofL_iterate_basic (by decide : 1 ≤ 2) 3
  simpa using (hge n).2

example (k j n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (hofL k)^[j] n < (hofL k)^[j + 1] n := by
  obtain ⟨_, _, _, _, _, _, _, hindex⟩ := hofL_iterate_basic hk j
  exact hindex n hn (Nat.lt_succ_self j)

-- For k = 2 the two columns of iterate values around the crossover are
-- (8, 13, 21) and (9, 13, 19). The shifted difference is thus (1, 0, -2).
example : ((hofL 3)^[5] 1 : ℤ) - (hofL 2)^[4] 1 = 1 ∧
    (hofL 3)^[6] 1 = (hofL 2)^[5] 1 ∧
    2 * (((hofL 3)^[7] 1 : ℤ) - (hofL 2)^[6] 1) = -4 ∧
    (hofL 3)^[7] 1 < (hofL 2)^[6] 1 := by
  have i₂ (j : ℕ) := (hofL_iterate_basic (by decide : 1 ≤ 2) j).2.2.2.1
  have i₃ (j : ℕ) := (hofL_iterate_basic (by decide : 1 ≤ 3) j).2.2.2.1
  have r₂ (j : ℕ) := (hofL_iterate_basic (by decide : 1 ≤ 2) j).2.2.2.2.1
  have r₃ (j : ℕ) := (hofL_iterate_basic (by decide : 1 ≤ 3) j).2.2.2.2.1
  have one₂ : hofL 2 1 = 2 := by simpa using i₂ 1 (by decide)
  have one₃ : hofL 3 1 = 2 := by simpa using i₃ 1 (by decide)
  norm_num [one₂, one₃, i₂ 2 (by decide), i₃ 2 (by decide),
    i₃ 3 (by decide), r₂ 3 (by decide), r₂ 4 (by decide), r₂ 5 (by decide),
    r₂ 6 (by decide), r₃ 4 (by decide), r₃ 5 (by decide), r₃ 6 (by decide), r₃ 7 (by decide)]

-- For k = 1 the first strict inequality lies beyond the quadratic range: 13 < 16.
example : (hofL 2)^[5] 1 = 13 ∧ (hofL 1)^[4] 1 = 16 := by
  have i₁ (j : ℕ) := (hofL_iterate_basic (by decide : 1 ≤ 1) j).2.2.2.1
  have i₂ (j : ℕ) := (hofL_iterate_basic (by decide : 1 ≤ 2) j).2.2.2.1
  have r₁ (j : ℕ) := (hofL_iterate_basic (by decide : 1 ≤ 1) j).2.2.2.2.1
  have r₂ (j : ℕ) := (hofL_iterate_basic (by decide : 1 ≤ 2) j).2.2.2.2.1
  have one₁ : hofL 1 1 = 2 := by simpa using i₁ 1 (by decide)
  have one₂ : hofL 2 1 = 2 := by simpa using i₂ 1 (by decide)
  norm_num [one₁, one₂, i₂ 2 (by decide),
    r₁ 2 (by decide), r₁ 3 (by decide), r₁ 4 (by decide),
    r₂ 3 (by decide), r₂ 4 (by decide), r₂ 5 (by decide)]

example : (hofL 2)^[5] 1 < (hofL 1)^[4] 1 :=
  (hofL_iterate_one_succ_sub (by decide : 1 ≤ 1)).2.2.2 4 (by decide)

-- The first interval at k = 2 has a non-unit witness, namely 3 at j = 4.
example : (hofL 3)^[5] 3 < (hofL 2)^[4] 3 :=
  (hofL_iterate_witness_gt (k := 2) (by decide)).1 4 (by decide) (by decide)

-- Past the crossover, the witness is 1.
example : (hofL 3)^[8] 1 < (hofL 2)^[7] 1 :=
  (hofL_iterate_witness_gt (k := 2) (by decide)).2 7 (by decide)

end MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic
