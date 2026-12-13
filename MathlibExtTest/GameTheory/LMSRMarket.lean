/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.LMSRMarket
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# LMSR market tests

Worked checks for `MathlibExt.GameTheory.LMSRMarket`:

* a three-outcome price calculation, the inverse of the price map, and a finite trade quote that
  differs from the instantaneous price;
* the log-score derivation of the cost, and a skewed market (nonuniform prices at zero shares)
  that satisfies the claim relation and the normalization but is not the LMSR;
* two share paths with the same endpoints, the same total and different trader allocations, and
  a one-shot best response;
* translation by a basket for every real `s` and `b > 0`, including a negative shift at a nonzero
  state; the cost function value `C (s, s)` is distinguished from the incremental cost `s`;
* the loss bound with positive liquidity: `n = 1` (loss zero, bound zero, attained), `n = 2`
  (zero-trade loss zero despite the positive bound; the bound is the supremum and is not
  attained), and a balanced basket against a one-outcome purchase;
* the liquidity boundary: at `b = -1` the zero-share loss exceeds `b * log 2`, and at `b = 0` the
  loss is not bounded by `b * log 2`, so `b ≤ 0` carries no economic guarantee.
-/

namespace MathlibExtTest.GameTheory.LMSRMarket

open scoped BigOperators
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)
open MathlibExt.GameTheory.LMSR

/-! ### Prices, inverse, quotes -/

/-- Three outcomes, shares `(0, b log 2, b log 3)`: prices `1/6, 1/3, 1/2`, cost `b log 6`. -/
theorem three_outcome_prices {b : ℝ} (hb : b ≠ 0) :
    lmsrPrice b ![0, b * Real.log 2, b * Real.log 3] 0 = 1 / 6 ∧
      lmsrPrice b ![0, b * Real.log 2, b * Real.log 3] 1 = 1 / 3 ∧
      lmsrPrice b ![0, b * Real.log 2, b * Real.log 3] 2 = 1 / 2 ∧
      lmsrCost b ![0, b * Real.log 2, b * Real.log 3] = b * Real.log 6 := by
  simp only [lmsrPrice, lmsrCost, Real.softmax, Real.logSumExp, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_div, mul_div_cancel_left₀ _ hb, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- No outcome has price zero at any finite share vector (here the three-outcome example). -/
theorem three_outcome_prices_pos (b : ℝ) (i : Fin 3) :
    0 < lmsrPrice b ![0, b * Real.log 2, b * Real.log 3] i :=
  lmsrPrice_pos b _ i

/-- The inverse of the price map at `(1/6, 1/3, 1/2)`. -/
theorem inverse_three {b : ℝ} (hb : b ≠ 0) :
    lmsrPrice b (fun i => b * Real.log (![1 / 6, 1 / 3, 1 / 2] i)) = ![1 / 6, 1 / 3, 1 / 2] :=
  lmsrPrice_mul_log hb (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

/-- The two inverse images `(0, b log 2, b log 3)` and `(b log (1/6), b log (1/3), b log (1/2))`
differ by the constant `b log (1/6)`. -/
theorem inverse_up_to_const {b : ℝ} (hb : b ≠ 0) :
    ∃ s : ℝ, (fun i => b * Real.log (![1 / 6, 1 / 3, 1 / 2] i)) =
      fun i => ![0, b * Real.log 2, b * Real.log 3] i + s := by
  refine (lmsrPrice_eq_lmsrPrice_iff hb ![0, b * Real.log 2, b * Real.log 3]
    (fun i => b * Real.log (![1 / 6, 1 / 3, 1 / 2] i))).1 ?_
  rw [inverse_three hb]
  funext i
  have h := three_outcome_prices hb
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

/-- Shares `(log 3, 0)` at `b = 1`. -/
theorem price_log3 : lmsrPrice 1 ![Real.log 3, 0] 0 = 3 / 4 ∧
    lmsrPrice 1 ![Real.log 3, 0] 1 = 1 / 4 := by
  simp only [lmsrPrice, Real.softmax, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

theorem cost_log3 : lmsrCost 1 ![Real.log 3, 0] = Real.log 4 := by
  simp only [lmsrCost, Real.logSumExp, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one, Real.exp_zero, one_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

theorem cost_zero_two (b : ℝ) : lmsrCost b (0 : Fin 2 → ℝ) = b * Real.log 2 := by
  rw [lmsrCost_zero, Fintype.card_fin]
  norm_num

/-- Buying `log 3` shares of outcome `0` from zero shares at `b = 1` costs `log 2`: more than the
initial price `1/2` times the quantity, less than the final price `3/4` times it. -/
theorem finite_quote :
    lmsrCost 1 ![Real.log 3, 0] - lmsrCost 1 (0 : Fin 2 → ℝ) = Real.log 2 ∧
      lmsrPrice 1 0 (0 : Fin 2) * Real.log 3 < Real.log 2 ∧
      Real.log 2 < lmsrPrice 1 ![Real.log 3, 0] 0 * Real.log 3 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h3 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h8 : 4 * Real.log 2 < 3 * Real.log 3 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) < 27)
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow,
      Real.log_pow] at h
    exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩
  · rw [cost_log3, cost_zero_two, h4]
    ring
  · rw [lmsrPrice_zero, Fintype.card_fin]
    norm_num
    linarith
  · rw [price_log3.1]
    linarith

/-! ### The log-score derivation -/

-- Normalization supplies nonemptiness; this application assumes only `Fintype ι`.
example {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b) (C : (ι → ℝ) → ℝ) (P : (ι → ℝ) → ι → ℝ)
    (hpos : ∀ q i, 0 < P q i) (hsum : ∀ q, ∑ i, P q i = 1) :
    ((∀ q i, q i - (C q - C 0) = b * (Real.log (P q i) - Real.log (P 0 i))) ∧
        C 0 = b * Real.log (Fintype.card ι) ∧ ∀ i j, P 0 i = P 0 j) ↔
      C = lmsrCost b ∧ P = lmsrPrice b :=
  logScoreClaim_iff hb C P hpos hsum

/-- The claim relation forces the LMSR cost: an abstract instance of the derivation, for any
cost and price functions on two outcomes satisfying the hypotheses. -/
theorem derived_cost {C : (Fin 2 → ℝ) → ℝ} {P : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hpos : ∀ q i, 0 < P q i) (hsum : ∀ q, ∑ i, P q i = 1)
    (hclaim : ∀ q i, q i - (C q - C 0) = 1 * (Real.log (P q i) - Real.log (P 0 i)))
    (hC0 : C 0 = 1 * Real.log 2) (hunif : P 0 0 = P 0 1) :
    C ![Real.log 3, 0] = Real.log 4 ∧ P ![Real.log 3, 0] 0 = 3 / 4 := by
  have h := (logScoreClaim_iff one_pos C P hpos hsum).1
    ⟨hclaim, by rw [Fintype.card_fin]; exact_mod_cast hC0, fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hunif]⟩
  rw [h.1, h.2]
  exact ⟨cost_log3, price_log3.1⟩

/-- Weights of a skewed market. -/
noncomputable def w : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- Partition function of the skewed market. -/
noncomputable def Z (q : Fin 2 → ℝ) : ℝ := ∑ i, w i * Real.exp (q i)

theorem Z_pos (q : Fin 2 → ℝ) : 0 < Z q := by
  simp only [Z, w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  positivity

theorem Z_zero : Z 0 = 1 := by
  simp only [Z, w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, Real.exp_zero]
  norm_num

/-- Skewed cost, normalized so that `skewC 0 = log 2`. -/
noncomputable def skewC (q : Fin 2 → ℝ) : ℝ := Real.log (Z q) + Real.log 2

/-- Skewed prices, `(1/4, 3/4)` at zero shares. -/
noncomputable def skewP (q : Fin 2 → ℝ) (i : Fin 2) : ℝ := w i * Real.exp (q i) / Z q

theorem w_pos (i : Fin 2) : 0 < w i := by
  fin_cases i <;> norm_num [w]

theorem skewP_pos (q : Fin 2 → ℝ) (i : Fin 2) : 0 < skewP q i :=
  div_pos (mul_pos (w_pos i) (Real.exp_pos _)) (Z_pos q)

theorem skewP_sum (q : Fin 2 → ℝ) : ∑ i, skewP q i = 1 := by
  simp only [skewP, ← Finset.sum_div]
  exact div_self (Z_pos q).ne'

/-- The skewed market satisfies the log-score claim relation and the normalization of the cost
at zero shares. -/
theorem skew_claim :
    (∀ q i, q i - (skewC q - skewC 0) =
        1 * (Real.log (skewP q i) - Real.log (skewP 0 i))) ∧
      skewC 0 = 1 * Real.log (Fintype.card (Fin 2)) := by
  have hlog : ∀ q i, Real.log (skewP q i) = Real.log (w i) + q i - Real.log (Z q) := by
    intro q i
    rw [skewP, Real.log_div (mul_pos (w_pos i) (Real.exp_pos _)).ne' (Z_pos q).ne',
      Real.log_mul (w_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨fun q i => ?_, ?_⟩
  · rw [hlog, hlog, skewC, skewC, Z_zero, Real.log_one, Pi.zero_apply]
    ring
  · rw [skewC, Z_zero, Real.log_one, Fintype.card_fin]
    norm_num

/-- The uniform-price clause of `logScoreClaim_iff` cannot be dropped: the skewed market
satisfies the other clauses but is not the LMSR. -/
theorem skew_not_lmsr : ¬ (skewC = lmsrCost 1 ∧ skewP = lmsrPrice 1) := by
  rintro ⟨-, hP⟩
  have h := congrFun (congrFun hP 0) 0
  rw [lmsrPrice_zero, Fintype.card_fin] at h
  simp only [skewP, Z_zero, w, Pi.zero_apply, Real.exp_zero, Matrix.cons_val_zero] at h
  norm_num at h

/-- The general derivation recovers the skewed cost difference from its claim relation. -/
theorem skew_cost_formula (q : Fin 2 → ℝ) :
    skewC q - skewC 0 = 1 * Real.log (∑ i, skewP 0 i * Real.exp (q i / 1)) :=
  (cost_sub_eq_of_logScoreClaim one_ne_zero skewP_pos skewP_sum skew_claim.1 q).1

/-! ### Paths and the one-shot trade -/

/-- Share path A at `b = 1`: `0`, then `(log 2, 0)`, then `(log 3, 0)`. -/
noncomputable def pathA : ℕ → Fin 2 → ℝ
  | 0 => 0
  | 1 => ![Real.log 2, 0]
  | _ => ![Real.log 3, 0]

/-- Share path B at `b = 1`: `0`, then `(0, log 2)`, then `(log 3, 0)`. -/
noncomputable def pathB : ℕ → Fin 2 → ℝ
  | 0 => 0
  | 1 => ![0, Real.log 2]
  | _ => ![Real.log 3, 0]

theorem price_mid : lmsrPrice 1 ![Real.log 2, 0] 0 = 2 / 3 ∧
    lmsrPrice 1 ![0, Real.log 2] 0 = 1 / 3 := by
  simp only [lmsrPrice, Real.softmax, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem price_zero_two : lmsrPrice 1 (0 : Fin 2 → ℝ) 0 = 1 / 2 := by
  rw [lmsrPrice_zero, Fintype.card_fin]
  norm_num

/-- Trader profit at outcome `0` for one step. -/
noncomputable def profit (q q' : Fin 2 → ℝ) : ℝ :=
  (q' 0 - q 0) - (lmsrCost 1 q' - lmsrCost 1 q)

/-- On path A the first trader earns `log (4/3)` at outcome `0`; on path B, `log (2/3)`. -/
theorem first_trader_profits :
    profit (pathA 0) (pathA 1) = Real.log (2 / 3) - Real.log (1 / 2) ∧
      profit (pathB 0) (pathB 1) = Real.log (1 / 3) - Real.log (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [profit, tradeProfit_eq_logScore 1 one_pos, one_mul]
    simp only [pathA]
    rw [price_mid.1, price_zero_two]
  · rw [profit, tradeProfit_eq_logScore 1 one_pos, one_mul]
    simp only [pathB]
    rw [price_mid.2, price_zero_two]

/-- The two first traders earn different amounts (one gains, one loses). -/
theorem allocations_differ : profit (pathA 0) (pathA 1) ≠ profit (pathB 0) (pathB 1) := by
  rw [first_trader_profits.1, first_trader_profits.2]
  intro h
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 : ℝ) / 3 < 2 / 3)
  linarith

/-- Both paths pay `log (3/4) - log (1/2)` in total at outcome `0`, the profit of a single trader
moving the shares from `0` to `(log 3, 0)`. -/
theorem paths_same_total :
    ∑ k ∈ Finset.range 2, profit (pathA k) (pathA (k + 1)) =
        Real.log (3 / 4) - Real.log (1 / 2) ∧
      ∑ k ∈ Finset.range 2, profit (pathB k) (pathB (k + 1)) =
        Real.log (3 / 4) - Real.log (1 / 2) ∧
      profit 0 ![Real.log 3, 0] = Real.log (3 / 4) - Real.log (1 / 2) := by
  have hA := (sum_range_tradeProfit one_pos pathA 2 0).1
  have hB := (sum_range_tradeProfit one_pos pathB 2 0).1
  simp only [pathA, pathB, one_mul] at hA hB
  rw [price_log3.1, price_zero_two] at hA hB
  refine ⟨hA, hB, ?_⟩
  rw [profit, tradeProfit_eq_logScore 1 one_pos, one_mul, price_log3.1, price_zero_two]

/-- The cost paid along either path is `log 2`, the cost of the direct trade `finite_quote`. -/
theorem paths_same_cost :
    ∑ k ∈ Finset.range 2, (lmsrCost 1 (pathA (k + 1)) - lmsrCost 1 (pathA k)) = Real.log 2 ∧
      ∑ k ∈ Finset.range 2, (lmsrCost 1 (pathB (k + 1)) - lmsrCost 1 (pathB k)) =
        Real.log 2 := by
  rw [Finset.sum_range_sub (fun k => lmsrCost 1 (pathA k)),
    Finset.sum_range_sub (fun k => lmsrCost 1 (pathB k))]
  exact ⟨finite_quote.1, finite_quote.1⟩

/-- Zero trading rounds and a path that never moves both earn nothing. -/
theorem no_trade_paths (q : Fin 2 → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range 0, profit (pathA k) (pathA (k + 1)) = 0 ∧
      ∑ k ∈ Finset.range n, profit ((fun _ => q) k) ((fun _ => q) (k + 1)) = 0 := by
  refine ⟨by simp, ?_⟩
  simp only [profit]
  exact (sum_range_tradeProfit one_pos (fun _ => q) n 0).2.trans (by ring)

theorem isSimplex_34 : IsSimplex (![3 / 4, 1 / 4] : Fin 2 → ℝ) :=
  (isSimplex_iff (![3 / 4, 1 / 4] : Fin 2 → ℝ)).2 ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- One-shot best response at belief `(3/4, 1/4)` and zero shares: moving to `(log 3, 0)`, whose
prices are the belief, strictly beats not trading, which earns `0`. -/
theorem best_response_beats_no_trade :
    0 < ∑ i : Fin 2, ![3 / 4, 1 / 4] i * ((![Real.log 3, 0] i - (0 : Fin 2 → ℝ) i) -
      (lmsrCost 1 ![Real.log 3, 0] - lmsrCost 1 (0 : Fin 2 → ℝ))) := by
  have hqs : lmsrPrice 1 ![Real.log 3, 0] = ![3 / 4, 1 / 4] := by
    funext i
    fin_cases i
    · exact price_log3.1
    · exact price_log3.2
  have hne : lmsrPrice 1 (0 : Fin 2 → ℝ) ≠ ![3 / 4, 1 / 4] := by
    intro h
    have := congrFun h 0
    rw [price_zero_two] at this
    norm_num at this
  have h := expectedTradeProfit_lt one_pos isSimplex_34 (q := 0) hqs hne
  simpa using h

/-! ### Translation -/

theorem basket_two (s : ℝ) : (![s, s] : Fin 2 → ℝ) = fun i => (0 : Fin 2 → ℝ) i + s := by
  funext i
  fin_cases i <;> simp

/-- For every `b > 0` and every real `s`, the cost function value at the basket `(s, s)` is
`C (s, s) = s + b log 2`, so buying the basket from zero shares has incremental cost `s`, and the
prices are `1/2, 1/2`. -/
theorem basket_cost_prices {b : ℝ} (hb : 0 < b) (s : ℝ) :
    lmsrCost b ![s, s] = s + b * Real.log 2 ∧ lmsrPrice b ![s, s] 0 = 1 / 2 ∧
      lmsrPrice b ![s, s] 1 = 1 / 2 := by
  rw [basket_two, lmsrCost_add_const hb.ne', lmsrPrice_add_const, lmsrPrice_add_const,
    cost_zero_two]
  simp only [lmsrPrice_zero, Fintype.card_fin]
  refine ⟨by ring, by norm_num, by norm_num⟩

/-- The basket with the negative shift `s = -3` at `b = 2`: cost function value
`C (-3, -3) = -3 + 2 log 2` (incremental cost `-3` from zero shares) and price `1/2`. -/
theorem basket_neg_three :
    lmsrCost 2 ![-3, -3] = -3 + 2 * Real.log 2 ∧ lmsrPrice 2 ![-3, -3] 0 = 1 / 2 :=
  ⟨(basket_cost_prices two_pos (-3)).1, (basket_cost_prices two_pos (-3)).2.1⟩

/-- A negative shift by `2` at the nonuniform state `(log 3, 0)`, `b = 1`: the cost function
value drops by exactly `2` and both prices stay `3/4, 1/4`. -/
theorem negative_shift_nonuniform :
    lmsrCost 1 ![Real.log 3 - 2, -2] = Real.log 4 - 2 ∧
      lmsrPrice 1 ![Real.log 3 - 2, -2] 0 = 3 / 4 ∧
      lmsrPrice 1 ![Real.log 3 - 2, -2] 1 = 1 / 4 := by
  have h : (![Real.log 3 - 2, -2] : Fin 2 → ℝ) = fun i => ![Real.log 3, 0] i + -2 := by
    funext i
    fin_cases i <;> simp [sub_eq_add_neg]
  rw [h, lmsrCost_add_const one_ne_zero, lmsrPrice_add_const, lmsrPrice_add_const, cost_log3]
  exact ⟨by ring, price_log3.1, price_log3.2⟩

/-! ### Worst-case loss -/

/-- `n = 1`, any `b ≠ 0`: the loss is zero at every share vector, and so is the bound `b log 1`.
-/
theorem loss_single_outcome {b : ℝ} (hb : b ≠ 0) (q : Fin 1 → ℝ) (i : Fin 1) :
    lmsrLoss b q i = 0 ∧ b * Real.log (Fintype.card (Fin 1)) = 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  refine ⟨?_, by simp⟩
  simp only [lmsrLoss, lmsrCost, Real.logSumExp, Fin.sum_univ_one, Real.log_exp,
    mul_div_cancel₀ _ hb, Pi.zero_apply, zero_div, Real.exp_zero, Real.log_one, mul_zero]
  ring

/-- `n = 1`, positive liquidity `b > 0`: the bound is attained (at zero shares). -/
theorem loss_single_attained {b : ℝ} (hb : 0 < b) :
    b * Real.log (Fintype.card (Fin 1)) ∈
      Set.range fun x : (Fin 1 → ℝ) × Fin 1 => lmsrLoss b x.1 x.2 :=
  ⟨(0, 0), by show lmsrLoss b 0 0 = _; rw [(loss_single_outcome hb.ne' 0 0).1, (loss_single_outcome hb.ne' 0 0).2]⟩

/-- `n = 2`, positive liquidity `b > 0`: zero shares give zero loss although the bound `b log 2`
is positive. -/
theorem loss_two_zero_trade {b : ℝ} (hb : 0 < b) (i : Fin 2) :
    lmsrLoss b 0 i = 0 ∧ 0 < b * Real.log (Fintype.card (Fin 2)) := by
  refine ⟨by simp [lmsrLoss], ?_⟩
  rw [Fintype.card_fin]
  exact mul_pos hb (Real.log_pos (by norm_num))

/-- `n = 2`, positive liquidity `b > 0`: `b log 2` is the supremum of the loss and is not
attained. -/
theorem loss_two_sup {b : ℝ} (hb : 0 < b) :
    sSup (Set.range fun x : (Fin 2 → ℝ) × Fin 2 => lmsrLoss b x.1 x.2) = b * Real.log 2 ∧
      b * Real.log 2 ∉ Set.range fun x : (Fin 2 → ℝ) × Fin 2 => lmsrLoss b x.1 x.2 := by
  have hlub := isLUB_range_lmsrLoss (ι := Fin 2) hb
  rw [Fintype.card_fin] at hlub
  refine ⟨hlub.csSup_eq ⟨_, (0, 0), rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  have h := lmsrLoss_lt (ι := Fin 2) hb (by simp) x.1 x.2
  rw [Fintype.card_fin] at h
  push_cast at h
  linarith

/-- `n = 2`, positive liquidity `b = 1`: a balanced basket of `s` shares of both outcomes leaves
the maker with zero loss at both outcomes, while buying `log 3` shares of outcome `0` costs the
maker
`log 3 - log 2 > 0` if outcome `0` occurs and gains it `log 2` otherwise. -/
theorem basket_vs_single_purchase (s : ℝ) :
    lmsrLoss 1 ![s, s] 0 = 0 ∧ lmsrLoss 1 ![s, s] 1 = 0 ∧
      lmsrLoss 1 ![Real.log 3, 0] 0 = Real.log 3 - Real.log 2 ∧
      0 < Real.log 3 - Real.log 2 ∧
      lmsrLoss 1 ![Real.log 3, 0] 1 = -Real.log 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [basket_two, lmsrLoss_add_const one_ne_zero]
    simp [lmsrLoss]
  · rw [basket_two, lmsrLoss_add_const one_ne_zero]
    simp [lmsrLoss]
  · simp only [lmsrLoss, cost_log3, cost_zero_two, Matrix.cons_val_zero, h4]
    ring
  · linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]
  · simp only [lmsrLoss, cost_log3, cost_zero_two, Matrix.cons_val_one, Matrix.cons_val_zero, h4]
    ring

/-! ### The liquidity boundary -/

/-- Negative liquidity `b = -1`, two outcomes, zero shares: the maker's loss is `0`, strictly above
`b * log 2 = -log 2`, so the bound `lmsrLoss_le` (which assumes `b > 0`) fails and `b < 0` gives
no economic guarantee. -/
theorem negative_liquidity_loss (i : Fin 2) :
    lmsrLoss (-1) (0 : Fin 2 → ℝ) i = 0 ∧
      (-1) * Real.log (Fintype.card (Fin 2)) < lmsrLoss (-1) (0 : Fin 2 → ℝ) i := by
  have h0 : lmsrLoss (-1) (0 : Fin 2 → ℝ) i = 0 := by simp [lmsrLoss]
  refine ⟨h0, ?_⟩
  rw [h0, Fintype.card_fin]
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  push_cast
  linarith

/-- Zero liquidity `b = 0`: the cost is identically `0`, so the loss at shares `(t, 0)` and
outcome `0` is `t`, which exceeds `0 * log 2 = 0` for every `t > 0`. -/
theorem zero_liquidity_loss (t : ℝ) (ht : 0 < t) :
    lmsrLoss 0 ![t, 0] 0 = t ∧ 0 * Real.log (Fintype.card (Fin 2)) < lmsrLoss 0 ![t, 0] 0 := by
  have h0 : lmsrLoss 0 ![t, 0] 0 = t := by simp [lmsrLoss, lmsrCost]
  refine ⟨h0, ?_⟩
  rw [h0, zero_mul]
  exact ht

end MathlibExtTest.GameTheory.LMSRMarket
