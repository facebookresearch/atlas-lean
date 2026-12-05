/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiLucasSplitting

open MetaMathlibExt

-- Λ₇ uses Λ₅ + 18, Λ₄ + 29, and Λ₅ + 29, in that order.
private theorem canonicalLucasSplitting_seven :
    canonicalLucasSplitting 7 = [(5, 18), (4, 29), (5, 29)] := by
  have h₆ : lucasNumber 6 = 18 := lucasNumber_add_one_eq_fib_add_fib 5
  have h₇ : lucasNumber 7 = 29 := lucasNumber_add_one_eq_fib_add_fib 6
  rw [show 7 = 1 + 6 by rfl, canonicalLucasSplitting_add_six,
    canonicalLucasSplitting_of_lt_six 5 (by decide),
    canonicalLucasSplitting_of_lt_six 4 (by decide), h₆, h₇]
  rfl

-- The pieces of Λ₆ cover [18,22], [23,24], and [25,29] without gaps.
example : IsLucasTiling 18 29 (canonicalLucasSplitting 6) := by
  rw [canonicalLucasSplitting_six]
  simp only [isLucasTiling_cons, isLucasTiling_nil, lucasInterval_four.1,
    lucasInterval_four.2, lucasInterval_three.1, lucasInterval_three.2]
  decide

-- The pieces of Λ₇ cover [30,35], [36,40], and [41,46] without gaps.
example : IsLucasTiling 30 46 (canonicalLucasSplitting 7) := by
  rw [canonicalLucasSplitting_seven]
  simp only [isLucasTiling_cons, isLucasTiling_nil, lucasInterval_four.1,
    lucasInterval_four.2, lucasInterval_five.1, lucasInterval_five.2]
  decide

-- Check the alphabet and both first nontrivial codes without using the theorem under test.
example (p : ℕ × ℕ) (hp : p ∈ canonicalLucasSplitting 6) : p.1 = 3 ∨ p.1 = 4 ∨ p.1 = 5 := by
  simp only [canonicalLucasSplitting_six, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

-- The first substitution step gives 434 on the even side and 545 on the odd side.
example :
    let κ := List.flatMap (fun x : ℕ ↦ if x = 3 then [5] else if x = 4 then [4, 3, 4]
      else [5, 4, 5])
    (canonicalLucasSplitting 6).map Prod.fst = κ^[1] [4] ∧
      (canonicalLucasSplitting 7).map Prod.fst = κ^[1] [5] := by
  intro κ
  rw [canonicalLucasSplitting_six, canonicalLucasSplitting_seven]
  exact ⟨rfl, rfl⟩

-- Λ₈ is the first even case whose recursive pieces include a nontrivial tiling.
example : IsLucasTiling (lucasIntervalLo 8) (lucasIntervalHi 8) (canonicalLucasSplitting 8) :=
  (lucasInterval_canonical_splitting_coding.1 8 (by decide)).2

-- Ξ₃ starts with [12,17]; the three translated pieces of Λ₆ cover [18,29].
example : IsLucasTiling 12 29 (canonicalLucasSplitting 5 ++ canonicalLucasSplitting 6) := by
  rw [canonicalLucasSplitting_of_lt_six 5 (by decide), canonicalLucasSplitting_six]
  simp only [List.cons_append, List.nil_append, isLucasTiling_cons, isLucasTiling_nil,
    lucasInterval_five.1, lucasInterval_five.2, lucasInterval_four.1, lucasInterval_four.2,
    lucasInterval_three.1, lucasInterval_three.2]
  decide

-- Check each tile index in the first union containing all three types of pieces.
example (p : ℕ × ℕ) (hp : p ∈ canonicalLucasSplitting 5 ++ canonicalLucasSplitting 6) :
    p.1 = 3 ∨ p.1 = 4 ∨ p.1 = 5 := by
  rw [canonicalLucasSplitting_of_lt_six 5 (by decide), canonicalLucasSplitting_six] at hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

-- One substitution sends b to ab, whose decoration is 5434. Read the same word off Ξ₃.
example : (canonicalLucasSplitting 5 ++ canonicalLucasSplitting 6).map Prod.fst =
    (['a', 'b'] : List Char).flatMap (fun c => if c = 'a' then [5, 4] else [3, 4]) := by
  rw [canonicalLucasSplitting_of_lt_six 5 (by decide), canonicalLucasSplitting_six]
  decide

example : (canonicalLucasSplitting 3 ++ canonicalLucasSplitting 4).map Prod.fst = [3, 4] :=
  xi_canonical_splitting_coding.2 0
