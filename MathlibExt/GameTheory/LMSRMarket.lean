/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.LMSR
public import MathlibExt.GameTheory.MarketScoringRule

/-!
# The logarithmic market scoring rule as a market scoring rule

This file connects the LMSR cost-function market maker of `MathlibExt.GameTheory.LMSR` with the
market scoring rule of `MathlibExt.GameTheory.MarketScoringRule`, with liquidity `b` and
outstanding shares `q : ι → ℝ` over a nonempty finite outcome type `ι` with `n` elements.

The economic results assume positive liquidity `b > 0`. The algebraic identities need only
`b ≠ 0`, and the price shift and the zero-share prices hold for every `b`; each result states its
hypothesis below. For `b ≤ 0` the definitions still compute but carry no economic guarantee: at
`b = -1` with two outcomes the maker's loss at zero shares is `0`, above `b * log 2 = -log 2`, and
at `b = 0` the cost is identically `0`, so the loss is unbounded.

## Main results

* `cost_sub_eq_of_logScoreClaim` (`b ≠ 0`), `logScoreClaim_iff` (`b > 0`): **the cost function is
  derived from the log score.** If a cost `C` and positive normalized prices `P` satisfy Hanson's
  claim relation
  (a trader who moves the shares from `0` to `q` earns `b` times the log-score difference of the
  prices), then exponentiating the relation and normalizing the prices forces
  `C q - C 0 = b * log ∑ i, P 0 i * exp (q i / b)`; with uniform prices at zero shares and the
  additive constant fixed by `C 0 = b * log n`, the pair is exactly `(lmsrCost b, lmsrPrice b)`.
  The converse direction is `tradeProfit_eq_logScore`.
* `lmsrPrice_mul_log`, `lmsrPrice_eq_lmsrPrice_iff` (`b ≠ 0`): the price map is inverted by
  `p ↦ (i ↦ b * log (p i))` on positive distributions, and two share vectors have the same prices
  exactly when they differ by a constant.
* `sum_range_tradeProfit` (`b > 0`): along any finite share path, total trader profit at
  outcome `i` is the telescoped log-score difference of the first and last prices, and equals the
  profit of one trader making the whole move (path independence).
* `expectedTradeProfit_lt` (`b > 0`): a risk-neutral trader with belief `p` who trades once
  strictly prefers any share vector whose prices are `p` to any whose prices are not.
* `lmsrCost_add_const` and `lmsrLoss_add_const` (`b ≠ 0`), `lmsrPrice_add_const` (every `b`):
  buying `s` shares of every outcome (any real `s`, negative included) has incremental cost
  exactly `s`, leaves every price unchanged and leaves the maker's loss unchanged.
* `lmsrPrice_zero` (every `b`): at zero shares every price is `1 / n`.
* `lmsrLoss_lt`, `isLUB_range_lmsrLoss` (`b > 0`): the worst-case maker loss `b * log n` is the
  least upper bound of the loss over all share vectors and outcomes, and it is never attained
  when `n > 1`.

## References

* R. Hanson, "Logarithmic market scoring rules for modular combinatorial information
  aggregation", Journal of Prediction Markets 1(1) (2007), 3–15, sections "Market Scoring
  Rules" and "Cost of Market Scoring Rules".
* Y. Chen and D. M. Pennock, "A utility framework for bounded-loss market makers", Proceedings
  of the 23rd Conference on Uncertainty in Artificial Intelligence (UAI 2007), section on
  cost-function market makers.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.GameTheory.LMSR

open scoped BigOperators
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)
open MathlibExt.GameTheory.ProperScoring (logRule)
open MathlibExt.GameTheory.MarketScoringRule (sum_range_increment expectedLogRatio_lt)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### Translation invariance -/

/-- For `b ≠ 0`, buying `s` shares of every outcome has incremental cost exactly `s`, for every
real `s`: `C (q + s • 1) = C q + s`. -/
theorem lmsrCost_add_const {b : ℝ} (hb : b ≠ 0) (q : ι → ℝ) (s : ℝ) :
    lmsrCost b (fun i => q i + s) = lmsrCost b q + s := by
  have h : (fun i => (q i + s) / b) = fun i => q i / b + s / b :=
    funext fun i => add_div _ _ _
  simp only [lmsrCost]
  rw [h, Real.logSumExp_add_const, mul_add, mul_div_cancel₀ s hb]

omit [Nonempty ι] in
/-- For every `b`, adding the same number of shares to every outcome leaves every LMSR price
unchanged. -/
theorem lmsrPrice_add_const (b : ℝ) (q : ι → ℝ) (s : ℝ) (i : ι) :
    lmsrPrice b (fun j => q j + s) i = lmsrPrice b q i := by
  have h : (fun j => (q j + s) / b) = fun j => q j / b + s / b :=
    funext fun j => add_div _ _ _
  simp only [lmsrPrice]
  rw [h, Real.softmax_add_const]

/-- For `b ≠ 0`, adding the same number of shares to every outcome leaves the maker's loss
unchanged. -/
theorem lmsrLoss_add_const {b : ℝ} (hb : b ≠ 0) (q : ι → ℝ) (s : ℝ) (i : ι) :
    lmsrLoss b (fun j => q j + s) i = lmsrLoss b q i := by
  simp only [lmsrLoss]
  rw [lmsrCost_add_const hb]
  ring

/-! ### Prices at zero shares and the inverse of the price map -/

omit [Nonempty ι] in
/-- For every `b`, at zero shares every outcome has price `1 / n`. -/
theorem lmsrPrice_zero (b : ℝ) (i : ι) :
    lmsrPrice b (0 : ι → ℝ) i = (Fintype.card ι : ℝ)⁻¹ := by
  simp [lmsrPrice, Real.softmax]

omit [Nonempty ι] in
/-- For `b ≠ 0`, the share vector `i ↦ b * log (p i)` has prices `p`, for every positive
distribution `p`. -/
theorem lmsrPrice_mul_log {b : ℝ} (hb : b ≠ 0) {p : ι → ℝ} (hpos : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) :
    lmsrPrice b (fun i => b * Real.log (p i)) = p := by
  funext i
  simp only [lmsrPrice, Real.softmax, mul_div_cancel_left₀ _ hb, Real.exp_log (hpos _), hsum,
    div_one]

/-- For `b ≠ 0`, two share vectors have the same LMSR prices exactly when they differ by a
constant. -/
theorem lmsrPrice_eq_lmsrPrice_iff {b : ℝ} (hb : b ≠ 0) (q q' : ι → ℝ) :
    lmsrPrice b q = lmsrPrice b q' ↔ ∃ s : ℝ, q' = fun i => q i + s := by
  constructor
  · intro h
    refine ⟨b * (Real.logSumExp (fun j => q' j / b) - Real.logSumExp (fun j => q j / b)), ?_⟩
    funext i
    have hi := congrArg (fun P => Real.log (P i)) h
    simp only [lmsrPrice, Real.log_softmax] at hi
    calc q' i = b * (q' i / b) := (mul_div_cancel₀ _ hb).symm
      _ = b * (q i / b) + b * (Real.logSumExp (fun j => q' j / b) -
            Real.logSumExp (fun j => q j / b)) := by
          rw [← mul_add]
          congr 1
          linarith
      _ = _ := by rw [mul_div_cancel₀ _ hb]
  · rintro ⟨s, rfl⟩
    funext i
    exact (lmsrPrice_add_const b q s i).symm

/-! ### The cost function derived from the log score -/

omit [Nonempty ι] in
/-- **Cost from the log-score claim relation.** Let `b ≠ 0`, let `C` be a cost function and let
`P` assign positive prices summing to one to every share vector. If moving the shares from `0` to
`q` earns `b` times the log-score difference of the prices at every outcome,
`q i - (C q - C 0) = b * (log (P q i) - log (P 0 i))`, then exponentiating and normalizing
determine the cost difference and the prices:
`C q - C 0 = b * log ∑ i, P 0 i * exp (q i / b)` and `P q` is the corresponding normalized
exponential family. -/
theorem cost_sub_eq_of_logScoreClaim {b : ℝ} (hb : b ≠ 0) {C : (ι → ℝ) → ℝ}
    {P : (ι → ℝ) → ι → ℝ} (hpos : ∀ q i, 0 < P q i) (hsum : ∀ q, ∑ i, P q i = 1)
    (hclaim : ∀ q i, q i - (C q - C 0) = b * (Real.log (P q i) - Real.log (P 0 i)))
    (q : ι → ℝ) :
    C q - C 0 = b * Real.log (∑ i, P 0 i * Real.exp (q i / b)) ∧
      ∀ i, P q i = P 0 i * Real.exp (q i / b) / ∑ j, P 0 j * Real.exp (q j / b) := by
  have hP : ∀ i, P q i = P 0 i * Real.exp (q i / b) / Real.exp ((C q - C 0) / b) := by
    intro i
    have h := hclaim q i
    have h' : Real.log (P q i) - Real.log (P 0 i) = (q i - (C q - C 0)) / b := by
      rw [eq_div_iff hb]
      linear_combination -h
    have hlog : Real.log (P q i) = Real.log (P 0 i) + (q i / b - (C q - C 0) / b) := by
      rw [← sub_div, ← h']
      ring
    rw [← Real.exp_log (hpos q i), hlog, Real.exp_add, Real.exp_sub, Real.exp_log (hpos 0 i),
      mul_div_assoc]
  have hZ : ∑ i, P 0 i * Real.exp (q i / b) = Real.exp ((C q - C 0) / b) := by
    have h1 := hsum q
    simp only [hP, ← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq (Real.exp_pos _).ne').mp h1
  refine ⟨?_, fun i => by rw [hZ]; exact hP i⟩
  rw [hZ, Real.log_exp, mul_div_cancel₀ _ hb]

omit [Nonempty ι] in
/-- **The LMSR is the unique normalized log market scoring rule.** For a finite outcome type `ι`
with `n` elements, liquidity `b > 0`, positive prices `P` summing to one at each share vector,
and a cost `C`, the log-score claim relation from zero shares, the normalization `C 0 = b * log n`
and uniform prices at zero shares hold exactly when `C` is the LMSR cost and `P` the LMSR price.
The normalization of `P` rules out the empty outcome type. -/
theorem logScoreClaim_iff {b : ℝ} (hb : 0 < b) (C : (ι → ℝ) → ℝ) (P : (ι → ℝ) → ι → ℝ)
    (hpos : ∀ q i, 0 < P q i) (hsum : ∀ q, ∑ i, P q i = 1) :
    ((∀ q i, q i - (C q - C 0) = b * (Real.log (P q i) - Real.log (P 0 i))) ∧
        C 0 = b * Real.log (Fintype.card ι) ∧ ∀ i j, P 0 i = P 0 j) ↔
      C = lmsrCost b ∧ P = lmsrPrice b := by
  haveI : Nonempty ι := by
    by_contra h
    letI : IsEmpty ι := not_nonempty_iff.mp h
    simpa using hsum 0
  constructor
  · rintro ⟨hclaim, hC0, hunif⟩
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hP0 : ∀ i, P 0 i = (Fintype.card ι : ℝ)⁻¹ := by
      intro i
      have h := hsum 0
      rw [Finset.sum_congr rfl (fun j _ => hunif j i), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at h
      exact eq_inv_of_mul_eq_one_right h
    have hZ : ∀ q : ι → ℝ, ∑ i, P 0 i * Real.exp (q i / b) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.exp (q i / b) := by
      intro q
      simp only [hP0, Finset.mul_sum]
    have key := fun q => cost_sub_eq_of_logScoreClaim hb.ne' hpos hsum hclaim q
    refine ⟨funext fun q => ?_, funext fun q => funext fun i => ?_⟩
    · have h := (key q).1
      rw [hZ, Real.log_mul (inv_ne_zero hn.ne') (Real.sum_exp_pos _).ne', Real.log_inv,
        hC0] at h
      simp only [lmsrCost, Real.logSumExp]
      linear_combination h
    · rw [(key q).2 i, hZ, hP0]
      simp only [lmsrPrice, Real.softmax]
      rw [mul_div_mul_left _ _ (inv_ne_zero hn.ne')]
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun q i => ?_, lmsrCost_zero b, fun i j => ?_⟩
    · have h := tradeProfit_eq_logScore b hb 0 q i
      rwa [Pi.zero_apply, sub_zero] at h
    · rw [lmsrPrice_zero, lmsrPrice_zero]

/-! ### Paths and one-shot trades -/

/-- **Path independence.** For liquidity `b > 0`, along a share path `q 0, …, q n`, where trader
`k` moves the shares
from `q k` to `q (k + 1)`, the traders' profits at outcome `i` sum to `b` times the log-score
difference of the last and first prices (the telescoped market scoring rule payments), which is
also the profit of a single trader moving the shares from `q 0` to `q n`. -/
theorem sum_range_tradeProfit {b : ℝ} (hb : 0 < b) (q : ℕ → ι → ℝ) (n : ℕ) (i : ι) :
    ∑ k ∈ Finset.range n,
        ((q (k + 1) i - q k i) - (lmsrCost b (q (k + 1)) - lmsrCost b (q k))) =
      b * (Real.log (lmsrPrice b (q n) i) - Real.log (lmsrPrice b (q 0) i)) ∧
    ∑ k ∈ Finset.range n,
        ((q (k + 1) i - q k i) - (lmsrCost b (q (k + 1)) - lmsrCost b (q k))) =
      (q n i - q 0 i) - (lmsrCost b (q n) - lmsrCost b (q 0)) := by
  have h : ∑ k ∈ Finset.range n,
        ((q (k + 1) i - q k i) - (lmsrCost b (q (k + 1)) - lmsrCost b (q k))) =
      b * (Real.log (lmsrPrice b (q n) i) - Real.log (lmsrPrice b (q 0) i)) := by
    rw [Finset.sum_congr rfl fun k _ => tradeProfit_eq_logScore b hb (q k) (q (k + 1)) i,
      ← Finset.mul_sum]
    congr 1
    exact sum_range_increment (logRule ι) (fun k => lmsrPrice b (q k)) n i
  exact ⟨h, h.trans (tradeProfit_eq_logScore b hb (q 0) (q n) i).symm⟩

/-- **One-shot strict best response in the LMSR.** For liquidity `b > 0`, a risk-neutral trader
with belief `p` facing shares `q` earns strictly more in expectation by moving the shares to any
`qs` whose prices are `p` than to any `q'` whose prices are not. Such a `qs` exists exactly when
`p` is positive (`lmsrPrice_mul_log`, `lmsrPrice_pos`). -/
theorem expectedTradeProfit_lt {b : ℝ} (hb : 0 < b) {p : ι → ℝ} (hp : IsSimplex p)
    {q q' qs : ι → ℝ} (hqs : lmsrPrice b qs = p) (hne : lmsrPrice b q' ≠ p) :
    ∑ i, p i * ((q' i - q i) - (lmsrCost b q' - lmsrCost b q)) <
      ∑ i, p i * ((qs i - q i) - (lmsrCost b qs - lmsrCost b q)) := by
  -- All prices are positive, so by `tradeProfit_eq_logScore` each expected profit is `b` times an
  -- expected log ratio of prices (`hrw`, local algebra); `expectedLogRatio_lt` compares those.
  have hppos : ∀ i, 0 < p i := fun i => by
    rw [← hqs]
    exact lmsrPrice_pos b qs i
  have hrw : ∀ r : ι → ℝ, ∑ i, p i * ((r i - q i) - (lmsrCost b r - lmsrCost b q)) =
      b * ∑ i, p i * Real.log (lmsrPrice b r i / lmsrPrice b q i) := by
    intro r
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tradeProfit_eq_logScore b hb q r i,
      Real.log_div (lmsrPrice_pos b r i).ne' (lmsrPrice_pos b q i).ne']
    ring
  have hsimp : IsSimplex (lmsrPrice b q') :=
    (isSimplex_iff _).2 ⟨lmsrPrice_nonneg b q', sum_lmsrPrice b q'⟩
  have h := expectedLogRatio_lt (lmsrPrice_pos b q) hp hppos hsimp (lmsrPrice_pos b q') hne
  rw [hrw q', hrw qs, hqs]
  exact mul_lt_mul_of_pos_left h hb

/-! ### Worst-case loss -/

omit [Nonempty ι] in
/-- For liquidity `b > 0` and at least two outcomes, the maker's loss is strictly below
`b * log n` at every share vector and outcome: the bound `lmsrLoss_le` is never attained. -/
theorem lmsrLoss_lt {b : ℝ} (hb : 0 < b) (hn : 1 < Fintype.card ι) (q : ι → ℝ) (i : ι) :
    lmsrLoss b q i < b * Real.log (Fintype.card ι) := by
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hn i
  have h1 : Real.exp (q i / b) < ∑ k, Real.exp (q k / b) :=
    Finset.single_lt_sum (f := fun k => Real.exp (q k / b)) hj (Finset.mem_univ i)
      (Finset.mem_univ j) (Real.exp_pos _) (fun k _ _ => (Real.exp_pos _).le)
  have h2 := Real.log_lt_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  have h3 : q i < lmsrCost b q := by
    rw [show q i = b * (q i / b) from (mul_div_cancel₀ _ hb.ne').symm]
    simp only [lmsrCost, Real.logSumExp]
    exact mul_lt_mul_of_pos_left h2 hb
  unfold lmsrLoss
  rw [lmsrCost_zero]
  linarith

/-- **The worst-case loss bound is sharp as a supremum.** For liquidity `b > 0`, `b * log n` is the
least upper bound of the maker's loss over all share vectors and outcomes. -/
theorem isLUB_range_lmsrLoss {b : ℝ} (hb : 0 < b) :
    IsLUB (Set.range fun x : (ι → ℝ) × ι => lmsrLoss b x.1 x.2)
      (b * Real.log (Fintype.card ι)) := by
  classical
  refine ⟨?_, fun a ha => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact lmsrLoss_le b hb x.1 x.2
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact le_of_tendsto' (tendsto_lmsrLoss_single b hb i) fun t => ha ⟨(Pi.single i t, i), rfl⟩

end MathlibExt.GameTheory.LMSR
