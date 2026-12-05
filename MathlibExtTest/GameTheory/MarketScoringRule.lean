/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.MarketScoringRule
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Market scoring rule tests

Worked checks for `MathlibExt.GameTheory.MarketScoringRule` with the quadratic rule
`quadraticRule (Fin 2)` (Atlas's quadratic score, `q i - (1 / 2) * ∑ j, q j ^ 2`) and the real log
rule:

* zero rounds, a repeated report and an arbitrary two-step path;
* two routes between the same reports pay the same total but split it differently between the
  two traders, and one trader making the whole move is paid the same total;
* the one-shot best response at belief `(3/4, 1/4)` against the uniform market report, with the
  value of the gain, and zero gain from not trading;
* the log rule: the genuine best response with positive old, target and alternative reports
  (alternative different from the belief), a tie when all three reports coincide, the
  totalized real comparison with an arbitrary old report, and a zero entry of the old report at
  which the totalized increment is a finite real number although the log-score gain is
  unbounded.
-/

namespace MathlibExtTest.GameTheory.MarketScoringRule

open scoped BigOperators
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)
open MathlibExt.GameTheory.ProperScoring
open MathlibExt.GameTheory.MarketScoringRule

/-- The quadratic rule on two outcomes. -/
noncomputable abbrev Q : ScoringRule (Fin 2) := quadraticRule (Fin 2)

theorem Q_apply (x y : ℝ) (i : Fin 2) :
    Q ![x, y] i = ![x, y] i - (1 / 2) * (x ^ 2 + y ^ 2) := by
  simp [Q, quadraticRule, Fin.sum_univ_two]

/-- Zero rounds: an empty path pays nothing. -/
theorem sum_increment_zero_rounds (r : ℕ → Fin 2 → ℝ) (i : Fin 2) :
    ∑ k ∈ Finset.range 0, increment Q (r k) (r (k + 1)) i = 0 := by
  rw [sum_range_increment, sub_self]

/-- Repeating the current report for `n` rounds pays nothing in total. -/
theorem sum_increment_repeated (q : Fin 2 → ℝ) (n : ℕ) (i : Fin 2) :
    ∑ k ∈ Finset.range n, increment Q ((fun _ => q) k) ((fun _ => q) (k + 1)) i = 0 := by
  rw [sum_range_increment, sub_self]

/-- No trade gains nothing. -/
theorem increment_no_trade (q : Fin 2 → ℝ) (i : Fin 2) : increment Q q q i = 0 :=
  sub_self _

/-- Route A: uniform, then `(3/4, 1/4)`, then the point mass on outcome `0`. -/
noncomputable def routeA : ℕ → Fin 2 → ℝ
  | 0 => ![1 / 2, 1 / 2]
  | 1 => ![3 / 4, 1 / 4]
  | _ => ![1, 0]

/-- Route B: uniform, then `(1/4, 3/4)`, then the point mass on outcome `0`. -/
noncomputable def routeB : ℕ → Fin 2 → ℝ
  | 0 => ![1 / 2, 1 / 2]
  | 1 => ![1 / 4, 3 / 4]
  | _ => ![1, 0]

/-- On route A the two traders are paid `3/16` and `1/16` at outcome `0`. -/
theorem routeA_payments :
    increment Q (routeA 0) (routeA 1) 0 = 3 / 16 ∧
      increment Q (routeA 1) (routeA 2) 0 = 1 / 16 := by
  simp only [increment, routeA, Q_apply]
  norm_num

/-- On route B the two traders are paid `-5/16` and `9/16` at outcome `0`. -/
theorem routeB_payments :
    increment Q (routeB 0) (routeB 1) 0 = -5 / 16 ∧
      increment Q (routeB 1) (routeB 2) 0 = 9 / 16 := by
  simp only [increment, routeB, Q_apply]
  norm_num

/-- Both routes pay `1/4` in total at outcome `0`, the same as one trader moving the report from
uniform to the point mass directly. -/
theorem routes_same_total :
    ∑ k ∈ Finset.range 2, increment Q (routeA k) (routeA (k + 1)) 0 = 1 / 4 ∧
      ∑ k ∈ Finset.range 2, increment Q (routeB k) (routeB (k + 1)) 0 = 1 / 4 ∧
      increment Q ![1 / 2, 1 / 2] ![1, 0] 0 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_range_increment]
    simp only [routeA, Q_apply]
    norm_num
  · rw [sum_range_increment]
    simp only [routeB, Q_apply]
    norm_num
  · simp only [increment, Q_apply]
    norm_num

/-- The two routes split the same total differently: the first trader is paid `3/16` on route A
and `-5/16` on route B. -/
theorem routes_different_allocation :
    increment Q (routeA 0) (routeA 1) 0 ≠ increment Q (routeB 0) (routeB 1) 0 := by
  rw [routeA_payments.1, routeB_payments.1]
  norm_num

theorem isSimplex_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) :
    IsSimplex ![x, y] :=
  (isSimplex_iff _).2 ⟨fun i => by fin_cases i <;> simpa, by simpa [Fin.sum_univ_two] using h⟩

/-- At belief `(3/4, 1/4)` against the uniform market report, reporting the belief gains `1/16`
in expectation, while jumping to the point mass on outcome `0` gains `0`. -/
theorem expected_gains :
    ∑ i, ![3 / 4, 1 / 4] i * increment Q ![1 / 2, 1 / 2] ![3 / 4, 1 / 4] i = 1 / 16 ∧
      ∑ i, ![3 / 4, 1 / 4] i * increment Q ![1 / 2, 1 / 2] ![1, 0] i = 0 := by
  simp only [Fin.sum_univ_two, increment, Q_apply]
  norm_num

/-- The general best response theorem, instantiated: the point mass is a strictly worse update
than the belief `(3/4, 1/4)`. -/
theorem pointMass_worse :
    ∑ i, ![3 / 4, 1 / 4] i * increment Q ![1 / 2, 1 / 2] ![1, 0] i <
      ∑ i, ![3 / 4, 1 / 4] i * increment Q ![1 / 2, 1 / 2] ![3 / 4, 1 / 4] i :=
  expectedIncrement_lt_of_isStrictlyProper (quadraticRule_isStrictlyProper (Fin 2))
    (isSimplex_pair (by norm_num) (by norm_num) (by norm_num))
    (isSimplex_pair (by norm_num) (by norm_num) (by norm_num))
    (by
      intro h
      have := congrFun h 0
      norm_num at this)
    _

/-- Totalized real comparison (`Real.log 0 = 0`): from any function `q` as the old report, entries
possibly zero, moving to the belief `(3/4, 1/4)` beats moving to the full-support report
`(1/2, 1/2)`. -/
theorem logRule_best_response (q : Fin 2 → ℝ) :
    ∑ i, ![3 / 4, 1 / 4] i * increment (logRule (Fin 2)) q ![1 / 2, 1 / 2] i <
      ∑ i, ![3 / 4, 1 / 4] i * increment (logRule (Fin 2)) q ![3 / 4, 1 / 4] i :=
  expectedIncrement_logRule_lt
    (isSimplex_pair (by norm_num) (by norm_num) (by norm_num))
    (isSimplex_pair (by norm_num) (by norm_num) (by norm_num))
    (fun i => by fin_cases i <;> norm_num)
    (by
      intro h
      have := congrFun h 0
      norm_num at this)
    q

/-- At the old report `(1, 0)`, which has a zero entry, the totalized increment of moving to
`(3/4, 1/4)` at outcome `1` is the finite number `log (1/4)`: Mathlib's `Real.log 0 = 0` stands
in for the infinite penalty of the old report, so this is not a log-score difference. -/
theorem logRule_totalized_increment :
    increment (logRule (Fin 2)) ![1, 0] ![3 / 4, 1 / 4] 1 = Real.log (1 / 4) := by
  simp [increment, logRule]

/-- Genuine log market scoring rule with positive old report `(1/2, 1/2)`, belief `(3/4, 1/4)`
and alternative `(1/3, 2/3) ≠ (3/4, 1/4)`: the compared expected log ratios are logs of positive
numbers, and the belief is the strictly better target. -/
theorem logRatio_best_response :
    ∑ i, ![3 / 4, 1 / 4] i * Real.log (![1 / 3, 2 / 3] i / ![1 / 2, 1 / 2] i) <
      ∑ i, ![3 / 4, 1 / 4] i * Real.log (![3 / 4, 1 / 4] i / ![1 / 2, 1 / 2] i) :=
  expectedLogRatio_lt (fun i => by fin_cases i <;> norm_num)
    (isSimplex_pair (by norm_num) (by norm_num) (by norm_num))
    (fun i => by fin_cases i <;> norm_num)
    (isSimplex_pair (by norm_num) (by norm_num) (by norm_num))
    (fun i => by fin_cases i <;> norm_num)
    (by
      intro h
      have := congrFun h 0
      norm_num at this)

/-- Genuine form, not trading: with the old report `(1/2, 1/2)` as the alternative, its expected
log ratio is exactly `0`, and the belief `(3/4, 1/4)` has the positive expected log ratio
`(3/4) log (3/2) + (1/4) log (1/2)`. -/
theorem logRatio_gain_over_no_trade :
    ∑ i, ![3 / 4, 1 / 4] i * Real.log (![1 / 2, 1 / 2] i / ![1 / 2, 1 / 2] i) = 0 ∧
      ∑ i, ![3 / 4, 1 / 4] i * Real.log (![3 / 4, 1 / 4] i / ![1 / 2, 1 / 2] i) =
        3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2) ∧
      0 < 3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2) := by
  have hpos := expectedLogRatio_lt (X := Fin 2) (p := ![3 / 4, 1 / 4]) (q := ![1 / 2, 1 / 2])
    (q' := ![1 / 2, 1 / 2]) (fun i => by fin_cases i <;> norm_num)
    (isSimplex_pair (by norm_num) (by norm_num) (by norm_num))
    (fun i => by fin_cases i <;> norm_num)
    (isSimplex_pair (by norm_num) (by norm_num) (by norm_num))
    (fun i => by fin_cases i <;> norm_num)
    (by
      intro h
      have := congrFun h 0
      norm_num at this)
  have h0 : ∑ i, ![3 / 4, 1 / 4] i * Real.log (![1 / 2, 1 / 2] i / ![1 / 2, 1 / 2] i) = 0 := by
    simp
  have h1 : ∑ i, ![3 / 4, 1 / 4] i * Real.log (![3 / 4, 1 / 4] i / ![1 / 2, 1 / 2] i) =
      3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨h0, h1, ?_⟩
  rw [← h1]
  linarith

/-- When the old report, the belief and the alternative are all `(1/2, 1/2)`, the two expected log
ratios are both `0`: they tie, so `expectedLogRatio_lt` needs `q' ≠ p`. -/
theorem logRatio_tie_all_equal :
    ∑ i, ![1 / 2, 1 / 2] i * Real.log (![1 / 2, 1 / 2] i / ![1 / 2, 1 / 2] i) = 0 ∧
      ¬ (∑ i, ![1 / 2, 1 / 2] i * Real.log (![1 / 2, 1 / 2] i / ![1 / 2, 1 / 2] i) <
        ∑ i, ![1 / 2, 1 / 2] i * Real.log (![1 / 2, 1 / 2] i / ![1 / 2, 1 / 2] i)) :=
  ⟨by simp, lt_irrefl _⟩

end MathlibExtTest.GameTheory.MarketScoringRule
