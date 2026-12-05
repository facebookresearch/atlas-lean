/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ProperScoring
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Market scoring rules

Hanson's market scoring rule turns a real-valued scoring rule `S` on a finite outcome type into
a sequential market. The market holds a current report `q`; a trader who moves it to `q'` is
paid `S q' i - S q i` when outcome `i` occurs (the *increment*), so each trader is paid the
score of their report minus the score of the report they replaced.

## Main results

* `increment`: the payment `S q' i - S q i` for moving the report from `q` to `q'`.
* `sum_range_increment`: along any finite report path `r 0, …, r n` (zero rounds and repeated
  reports allowed), the increments telescope to `S (r n) i - S (r 0) i`, so the market maker's
  total payment depends only on the first and last reports.
* `expected_increment`: the expected increment under belief weights `p` is the difference of
  the expected scores of the new and the old report.
* `expectedIncrement_lt_of_isStrictlyProper`: for a strictly proper rule, a risk-neutral trader
  with belief `p` who updates the market once (myopically) strictly prefers reporting `p` to any
  other distribution, whatever the current report.
* `expectedLogRatio_lt`: the one-shot strict best response for the logarithmic market scoring
  rule in its genuine form. The old report, the belief (the target report) and an alternative
  report different from the belief all have positive entries, and the statement compares
  expected log ratios `log (r i / q i)` of positive numbers, so no difference of two infinite
  scores is formed. If the alternative equals the belief the two sides tie.
* `expectedIncrement_logRule_lt`: the totalized real comparison behind it, for the real log rule
  `ProperScoring.logRule` with Mathlib's convention `Real.log 0 = 0`. Only the alternative report
  is required to have full support; the old report and the belief may have zero entries, and then
  some increments are totalized real values rather than log-score differences. The real log rule
  is not strictly proper on the whole simplex (`ProperScoring.logRule_notStrictlyProper`), which is
  why the alternative is restricted.

## Non-goals

Only one myopic update is analysed: a trader who trades repeatedly and strategically, or who
anticipates later traders, is not covered. Nothing here concerns calibration of the final
report.

## References

* R. Hanson, "Logarithmic market scoring rules for modular combinatorial information
  aggregation", Journal of Prediction Markets 1(1) (2007), 3–15, section "Market Scoring Rules".
* B. Waggoner, NETS 412 (University of Pennsylvania), lecture 23, 20 April 2017, §2.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.GameTheory.MarketScoringRule

open scoped BigOperators
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)
open MathlibExt.GameTheory.ProperScoring

variable {X : Type*}

/-- The market-scoring-rule payment to a trader who moves the market report from `q` to `q'`,
when outcome `i` occurs: `S q' i - S q i`. -/
def increment (S : ScoringRule X) (q q' : X → ℝ) (i : X) : ℝ :=
  S q' i - S q i

/-- **Telescoping of market scoring rule payments.** Along a report path `r 0, r 1, …, r n`,
where trader `k` moves the report from `r k` to `r (k + 1)`, the payments at a fixed outcome `i`
sum to `S (r n) i - S (r 0) i`. The path is arbitrary: `n = 0` (no trade), repeated reports and
returns to earlier reports are allowed. -/
theorem sum_range_increment (S : ScoringRule X) (r : ℕ → X → ℝ) (n : ℕ) (i : X) :
    ∑ k ∈ Finset.range n, increment S (r k) (r (k + 1)) i = S (r n) i - S (r 0) i :=
  Finset.sum_range_sub (fun k => S (r k) i) n

variable [Fintype X]

/-- The expected increment of moving the report from `q` to `q'` under the weights `p` is the
expected score of `q'` minus that of `q`. -/
theorem expected_increment (S : ScoringRule X) (p q q' : X → ℝ) :
    ∑ i, p i * increment S q q' i = expectedScore X S p q' - expectedScore X S p q := by
  simp only [increment, expectedScore, mul_sub, Finset.sum_sub_distrib]

/-- **One-shot strict best response in a market scoring rule.** For a strictly proper rule `S`,
a risk-neutral trader with belief `p` facing any current report `q` strictly prefers moving the
market to `p` over moving it to any other distribution `q'`. With `q = p` this says that not
trading is optimal (the increment of `p` to `p` is zero). -/
theorem expectedIncrement_lt_of_isStrictlyProper {S : ScoringRule X}
    (hS : IsStrictlyProper X S) {p q' : X → ℝ} (hp : IsSimplex p) (hq' : IsSimplex q')
    (hne : q' ≠ p) (q : X → ℝ) :
    ∑ i, p i * increment S q q' i < ∑ i, p i * increment S q p i := by
  rw [expected_increment, expected_increment]
  have hle := hS.1 p q' hp hq'
  have hne' : expectedScore X S p q' ≠ expectedScore X S p p :=
    fun h => hne (hS.2 p q' hp hq' h)
  linarith [lt_of_le_of_ne hle hne']

/-- **Totalized real comparison for the log market scoring rule.** With the real log rule
(`Real.log 0 = 0`), for a belief `p`, any other full-support distribution `q'` and any function
`q` as the old report, the expected increment of moving to `p` strictly exceeds that of moving to
`q'`. When `q` or `p` has a zero entry, some of these increments are totalized real values, not
log-score differences; `expectedLogRatio_lt` is the genuine statement. -/
theorem expectedIncrement_logRule_lt {p q' : X → ℝ} (hp : IsSimplex p) (hq' : IsSimplex q')
    (hpos : ∀ i, 0 < q' i) (hne : q' ≠ p) (q : X → ℝ) :
    ∑ i, p i * increment (logRule X) q q' i < ∑ i, p i * increment (logRule X) q p i := by
  rw [expected_increment, expected_increment]
  have h := logScore_lt_of_fullSupport X p q' hp hq' hne hpos
  simp only [expectedScore, logRule]
  linarith

/-- **One-shot strict best response for the logarithmic market scoring rule.** Let the old
report `q`, the belief `p` (the target report) and an alternative report `q' ≠ p` have positive
entries, with `p` and `q'` distributions. Then the expected log ratio under `p` of `p` against
`q` strictly exceeds that of `q'` against `q`:
`∑ i, p i * log (q' i / q i) < ∑ i, p i * log (p i / q i)`. If `q' = p` the two sides tie. -/
theorem expectedLogRatio_lt {p q q' : X → ℝ} (hq : ∀ i, 0 < q i) (hp : IsSimplex p)
    (hppos : ∀ i, 0 < p i) (hq' : IsSimplex q') (hq'pos : ∀ i, 0 < q' i) (hne : q' ≠ p) :
    ∑ i, p i * Real.log (q' i / q i) < ∑ i, p i * Real.log (p i / q i) := by
  -- For positive `r`, `log (r i / q i)` is the log-rule increment from `q` to `r` (local algebra).
  have hrw : ∀ r : X → ℝ, (∀ i, 0 < r i) →
      ∑ i, p i * Real.log (r i / q i) = ∑ i, p i * increment (logRule X) q r i :=
    fun r hr => Finset.sum_congr rfl fun i _ => by
      rw [Real.log_div (hr i).ne' (hq i).ne']
      rfl
  rw [hrw q' hq'pos, hrw p hppos]
  exact expectedIncrement_logRule_lt hp hq' hq'pos hne q

end MathlibExt.GameTheory.MarketScoringRule
