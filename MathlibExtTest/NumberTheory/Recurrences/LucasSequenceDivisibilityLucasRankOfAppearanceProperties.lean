/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic

/-! # Tests for Lucas ranks of appearance

These tests use Fibonacci and Pell sequences and `U(19, 18)`. They exercise the ten properties,
the discriminant and Jacobi-symbol branches, stabilization before prime-power growth, and the
exceptional Fibonacci ranks at powers of two.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 2.4 (`integers-2025-A107-thm-2-4`).
-/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace LucasSequenceDivisibilityLucasRankOfAppearanceProperties


open MetaMathlibExt

private def pell : LucasSequenceParams := ⟨2, -1, by decide⟩
private def negativePell : LucasSequenceParams := ⟨-2, -1, by decide⟩
private def geometric : LucasSequenceParams := ⟨19, 18, by decide⟩

private theorem rank_from_minimum (L : LucasSequenceParams) (m n : ℕ) (hn : 0 < n)
    (hd : (m : ℤ) ∣ lucasU L n)
    (hsmall : ∀ i, 0 < i → i < n → ¬ (m : ℤ) ∣ lucasU L i) :
    lucasRankOfAppearance L m = n := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hn, hd⟩, fun i hi => ?_⟩
  exact Nat.le_of_not_gt (fun hlt => hsmall i hi.1 hlt hi.2)

private theorem fibonacci_rank_two : lucasRankOfAppearance fibonacciLucasParams 2 = 3 := by
  apply rank_from_minimum _ _ _ (by decide) (by norm_num [lucasU, fibonacciLucasParams])
  intro i hi hlt
  interval_cases i <;> norm_num [lucasU, fibonacciLucasParams]

private theorem fibonacci_rank_three : lucasRankOfAppearance fibonacciLucasParams 3 = 4 := by
  apply rank_from_minimum _ _ _ (by decide) (by norm_num [lucasU, fibonacciLucasParams])
  intro i hi hlt
  interval_cases i <;> norm_num [lucasU, fibonacciLucasParams]

private theorem fibonacci_rank_four : lucasRankOfAppearance fibonacciLucasParams 4 = 6 := by
  apply rank_from_minimum _ _ _ (by decide) (by norm_num [lucasU, fibonacciLucasParams])
  intro i hi hlt
  interval_cases i <;> norm_num [lucasU, fibonacciLucasParams]

private theorem fibonacci_rank_eight : lucasRankOfAppearance fibonacciLucasParams 8 = 6 := by
  apply rank_from_minimum _ _ _ (by decide) (by norm_num [lucasU, fibonacciLucasParams])
  intro i hi hlt
  interval_cases i <;> norm_num [lucasU, fibonacciLucasParams]

example : (3 : ℤ) ∣ lucasU fibonacciLucasParams 8 := by
  apply ((lucasRankOfAppearance_properties fibonacciLucasParams).1 3 8
    (by decide) (by decide) (by norm_num [fibonacciLucasParams])).mpr
  rw [fibonacci_rank_three]
  decide

example : ¬ (3 : ℤ) ∣ lucasU fibonacciLucasParams 6 := by
  intro hd
  have h := ((lucasRankOfAppearance_properties fibonacciLucasParams).1 3 6
    (by decide) (by decide) (by norm_num [fibonacciLucasParams])).mp hd
  rw [fibonacci_rank_three] at h
  exact (by decide : ¬ 4 ∣ 6) h

example : (3 : ℤ) ∣ lucasU fibonacciLucasParams 4 := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.1 3
    (by norm_num) (by decide) (by norm_num [fibonacciLucasParams])
  norm_num [fibonacciLucasParams] at h
  exact h

example : (11 : ℤ) ∣ lucasU fibonacciLucasParams 10 := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.1 11
    (by norm_num) (by decide) (by norm_num [fibonacciLucasParams])
  norm_num [fibonacciLucasParams] at h
  exact h

example : (5 : ℤ) ∣ lucasU fibonacciLucasParams 5 := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.1 5
    (by norm_num) (by decide) (by norm_num [fibonacciLucasParams])
  norm_num [fibonacciLucasParams] at h
  exact h

example : lucasRankOfAppearance fibonacciLucasParams 5 = 5 :=
  (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.1 5 (by norm_num)
    (by norm_num [fibonacciLucasParams]) (by norm_num [fibonacciLucasParams])

example : lucasRankOfAppearance pell 2 = 2 :=
  (lucasRankOfAppearance_properties pell).2.2.1 2 (by norm_num)
    (by norm_num [pell]) (by norm_num [pell])

example : (29 : ℤ) ∣ lucasU fibonacciLucasParams 14 := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.1 29
    (by norm_num) (by norm_num [fibonacciLucasParams])
  norm_num [fibonacciLucasParams] at h
  exact h

example : ¬ (11 : ℤ) ∣ lucasU fibonacciLucasParams 5 := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.1 11
    (by norm_num) (by norm_num [fibonacciLucasParams])
  norm_num [fibonacciLucasParams] at h
  exact h

example : (13 : ℤ) ∣ lucasU fibonacciLucasParams 7 := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.1 13
    (by norm_num) (by norm_num [fibonacciLucasParams])
  norm_num [fibonacciLucasParams] at h
  exact h

example : ¬ (3 : ℤ) ∣ lucasU fibonacciLucasParams 2 := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.1 3
    (by norm_num) (by norm_num [fibonacciLucasParams])
  norm_num [fibonacciLucasParams] at h
  exact h

private theorem geometric_rank (m : ℕ) (hm : 0 < m) (hc : Int.gcd m 18 = 1)
    (hd : (m : ℤ) ∣ 343) (hn : ¬ (m : ℤ) ∣ 1) : lucasRankOfAppearance geometric m = 3 := by
  have hcrit := (lucasRankOfAppearance_properties geometric).1
  have hdiv : lucasRankOfAppearance geometric m ∣ 3 :=
    (hcrit m 3 hm (by decide) hc).mp (by simpa [lucasU, geometric] using hd)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with heq | heq
  · exact (hn (by
      have h := (hcrit m 1 hm (by decide) hc).mpr (by rw [heq])
      simpa only [lucasU_one] using h)).elim
  · exact heq

private theorem geometric_rank_seven : lucasRankOfAppearance geometric 7 = 3 :=
  geometric_rank 7 (by decide) (by norm_num) (by norm_num) (by norm_num)

private theorem geometric_rank_cube : lucasRankOfAppearance geometric (7 ^ 3) = 3 :=
  geometric_rank (7 ^ 3) (by decide) (by norm_num) (by norm_num) (by norm_num)

private theorem geometric_first_jump :
    lucasRankOfAppearance geometric (7 ^ (3 + 1)) ≠ lucasRankOfAppearance geometric 7 := by
  intro heq
  have h := ((lucasRankOfAppearance_properties geometric).1 (7 ^ (3 + 1)) 3
    (by decide) (by decide) (by norm_num [geometric])).mpr
      (by rw [heq, geometric_rank_seven])
  norm_num [lucasU, geometric] at h

private theorem geometric_rank_square : lucasRankOfAppearance geometric (7 ^ 2) = 3 := by
  have h := (lucasRankOfAppearance_properties geometric).2.2.2.2.1 7 3
    (by norm_num) (by decide) (by norm_num [geometric])
    (geometric_rank_cube.trans geometric_rank_seven.symm) geometric_first_jump 2 (by decide)
  simpa [geometric_rank_seven] using h

example : lucasRankOfAppearance geometric (7 ^ 3) = 3 := by
  have h := (lucasRankOfAppearance_properties geometric).2.2.2.2.1 7 3
    (by norm_num) (by decide) (by norm_num [geometric])
    (geometric_rank_cube.trans geometric_rank_seven.symm) geometric_first_jump 3 (by decide)
  simpa [geometric_rank_seven] using h

private theorem geometric_rank_fourth : lucasRankOfAppearance geometric (7 ^ 4) = 21 := by
  have h := (lucasRankOfAppearance_properties geometric).2.2.2.2.1 7 3
    (by norm_num) (by decide) (by norm_num [geometric])
    (geometric_rank_cube.trans geometric_rank_seven.symm) geometric_first_jump 4 (by decide)
  simpa [geometric_rank_seven] using h

example : lucasRankOfAppearance geometric (7 ^ 5) = 147 := by
  have h := (lucasRankOfAppearance_properties geometric).2.2.2.2.1 7 3
    (by norm_num) (by decide) (by norm_num [geometric])
    (geometric_rank_cube.trans geometric_rank_seven.symm) geometric_first_jump 5 (by decide)
  simpa [geometric_rank_seven] using h

example : lucasRankOfAppearance fibonacciLucasParams 3 ∣
    lucasRankOfAppearance fibonacciLucasParams 9 :=
  (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.2.2.1 3 9
    (by decide) (by decide) (by norm_num [fibonacciLucasParams]) (by decide)

example : (Int.gcd (lucasU fibonacciLucasParams 6) (lucasU fibonacciLucasParams 9) : ℤ) = 2 := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.2.2.2.1
    (by norm_num [fibonacciLucasParams]) 6 9 (by decide) (by decide)
  convert h using 1; norm_num [lucasU, fibonacciLucasParams]

example : (Int.gcd (lucasU negativePell 4) (lucasU negativePell 6) : ℤ) = 2 := by
  have h := (lucasRankOfAppearance_properties negativePell).2.2.2.2.2.2.1
    (by norm_num [negativePell]) 4 6 (by decide) (by decide)
  convert h using 1; norm_num [lucasU, negativePell]

example : lucasRankOfAppearance fibonacciLucasParams 12 = 12 := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.2.2.2.2.1 3 4
    (by decide) (by decide) (by decide) (by norm_num [fibonacciLucasParams])
  simpa only [fibonacci_rank_three, fibonacci_rank_four,
    show Nat.lcm 4 6 = 12 from rfl] using h

example (n : ℕ) (hn : 1 ≤ n) : ¬ (3 : ℤ) ∣ lucasU geometric n :=
  (lucasRankOfAppearance_properties geometric).2.2.2.2.2.2.2.2.1
    (by norm_num [geometric]) 3 (by norm_num) (by norm_num [geometric]) n hn

example : (3 : ℤ) ≡ -1 [ZMOD 4] := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.2.2.2.2.2.2
    (by norm_num [fibonacciLucasParams]) 3 (by norm_num) (by decide)
    (by norm_num [fibonacciLucasParams])
  rw [fibonacci_rank_three] at h
  norm_num [fibonacciLucasParams] at h
  exact h

example : (11 : ℤ) ≡ 1 [ZMOD lucasRankOfAppearance fibonacciLucasParams 11] := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.2.2.2.2.2.2
    (by norm_num [fibonacciLucasParams]) 11 (by norm_num) (by decide)
    (by norm_num [fibonacciLucasParams])
  norm_num [fibonacciLucasParams] at h
  exact h

example : lucasRankOfAppearance fibonacciLucasParams 2 = 3 ∧
    lucasRankOfAppearance fibonacciLucasParams 4 = 6 ∧
    lucasRankOfAppearance fibonacciLucasParams 8 = 6 ∧
    lucasRankOfAppearance fibonacciLucasParams 8 ≠
      2 * lucasRankOfAppearance fibonacciLucasParams 4 := by
  rw [fibonacci_rank_two, fibonacci_rank_four, fibonacci_rank_eight]
  decide

example : (49 : ℤ) ∣ lucasU geometric 6 := by
  apply ((lucasRankOfAppearance_properties geometric).1 49 6
    (by decide) (by decide) (by norm_num [geometric])).mpr
  rw [show lucasRankOfAppearance geometric 49 = 3 from geometric_rank_square]
  decide

example : ¬ (49 : ℤ) ∣ lucasU geometric 4 := by
  intro hd
  have h := ((lucasRankOfAppearance_properties geometric).1 49 4
    (by decide) (by decide) (by norm_num [geometric])).mp hd
  rw [show lucasRankOfAppearance geometric 49 = 3 from geometric_rank_square] at h
  exact (by decide : ¬ 3 ∣ 4) h

example : 3 ∣ 21 := by
  have h := (lucasRankOfAppearance_properties geometric).2.2.2.2.2.1 7 (7 ^ 4)
    (by decide) (by decide) (by norm_num [geometric]) (by norm_num)
  simpa only [geometric_rank_seven, geometric_rank_fourth] using h

private theorem geometric_rank_five : lucasRankOfAppearance geometric 5 = 4 := by
  apply rank_from_minimum _ _ _ (by decide) (by norm_num [lucasU, geometric])
  intro i hi hlt
  interval_cases i <;> norm_num [lucasU, geometric]

example : lucasRankOfAppearance geometric 245 = 12 := by
  have h := (lucasRankOfAppearance_properties geometric).2.2.2.2.2.2.2.1 49 5
    (by decide) (by decide) (by decide) (by norm_num [geometric])
  simpa only [show lucasRankOfAppearance geometric 49 = 3 from geometric_rank_square,
    geometric_rank_five, show Nat.lcm 3 4 = 12 from rfl] using h

example (n : ℕ) (hn : 1 ≤ n) : ¬ (2 : ℤ) ∣ lucasU geometric n :=
  (lucasRankOfAppearance_properties geometric).2.2.2.2.2.2.2.2.1
    (by norm_num [geometric]) 2 (by norm_num) (by norm_num [geometric]) n hn

example : (7 : ℤ) ≡ 1 [ZMOD 3] := by
  have h := (lucasRankOfAppearance_properties geometric).2.2.2.2.2.2.2.2.2
    (by norm_num [geometric]) 7 (by norm_num) (by decide) (by norm_num [geometric])
  rw [geometric_rank_seven] at h
  norm_num [geometric] at h
  exact h

example : (5 : ℤ) ≡ 0 [ZMOD 5] := by
  have h := (lucasRankOfAppearance_properties fibonacciLucasParams).2.2.2.2.2.2.2.2.2
    (by norm_num [fibonacciLucasParams]) 5 (by norm_num) (by decide)
    (by norm_num [fibonacciLucasParams])
  rw [(lucasRankOfAppearance_properties fibonacciLucasParams).2.2.1 5 (by norm_num)
    (by norm_num [fibonacciLucasParams]) (by norm_num [fibonacciLucasParams])] at h
  convert h using 1; norm_num [fibonacciLucasParams]

end LucasSequenceDivisibilityLucasRankOfAppearanceProperties
end MathlibExtTest.NumberTheory.Recurrences
