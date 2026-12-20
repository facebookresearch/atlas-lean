/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# Stopping on the last Bernoulli success

Use finite nonnegative odds in chronological order. Dividing out the probability of the
all-failure trajectory gives it weight one. At a success, the weight of winning by stopping
is then one, to be compared with the best continuation weight. This yields Bruss's backward
odds threshold, its value, the lower bound $1/e$ when the odds sum to at least one, and the
limit of the value for $n$ equal odds $1/n$.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped NNReal Topology
namespace ProbabilityTheory.LastSuccess

/-- **Winning event for a rule based on the observed history.**
The rule takes the previous outcomes in chronological order and the newly observed bit, and
returns `true` to stop. A win requires the first stop to be at a success and every later trial
to fail. Never stopping, or observing no success at all, loses.

Source: F. T. Bruss, *Sum the odds to one and stop* (2000), as restated in his
*Odds-theorem and monotonicity* (2019), [§2, p. 27](https://wydawnictwa.ptm.org.pl/index.php/matematyka-stosowana/article/download/6481/5991#page=3),
for the last-success stopping problem. The Boolean history formulation is used here. -/
@[expose] public def wins (rule : List Bool → Bool → Bool) : List Bool → Bool
  | [] => false
  | b :: t => if rule [] b then b && !t.contains true else wins (fun h ↦ rule (b :: h)) t

local macro "bias" : term => `(fun a : ℝ≥0 ↦
  (⟨(a : ℝ) / (1 + a), div_nonneg a.2 (by positivity),
    (div_le_one (by positivity)).2 (by linarith)⟩ : unitInterval))

/-- **Probability of stopping on the last success.**
The entries of $r$ are the independent trials' odds, so the success probability at odds $a$
is $a/(1+a)$. Evaluate the winning event of the history-dependent rule under the product of
these Bernoulli laws. This parameterization includes zero probabilities but not certain successes.

Source: F. T. Bruss, *Sum the odds to one and stop* (2000), as restated in his
*Odds-theorem and monotonicity* (2019), [§2, equation (1), p. 27](https://wydawnictwa.ptm.org.pl/index.php/matematyka-stosowana/article/download/6481/5991#page=3),
for the odds and independent trials. -/
@[expose] public def winProb (r : List ℝ≥0) (rule : List Bool → Bool → Bool) : ℝ :=
  (Measure.pi (fun i : Fin r.length ↦ bernoulliMeasure true false (bias (r.get i)))).real
    {w | wins rule (List.ofFn w) = true}

/-- **Bruss's odds threshold, counted from zero.**
Skip the prefix preceding the last suffix whose odds sum reaches one. If the full sum is
below one, skip nothing. A suffix summing to exactly one qualifies.

Source: F. T. Bruss, *Sum the odds to one and stop* (2000), as restated in his
*Odds-theorem and monotonicity* (2019), [§2, Definitions 2.1–2.2, p. 27](https://wydawnictwa.ptm.org.pl/index.php/matematyka-stosowana/article/download/6481/5991#page=3),
for the threshold, indexed here from zero. -/
@[expose] public def threshold : List ℝ≥0 → ℕ
  | [] => 0
  | _ :: t => if 1 ≤ t.sum then threshold t + 1 else 0

/-- **First success after skipping a prefix.**
Ignore the first $k$ outcomes and then stop at the first success, if any.

Source: F. T. Bruss, *Sum the odds to one and stop* (2000), as restated in his
*Odds-theorem and monotonicity* (2019), [§2, p. 27, following (1)](https://wydawnictwa.ptm.org.pl/index.php/matematyka-stosowana/article/download/6481/5991#page=3),
for stopping at the first success at or after the threshold. -/
@[expose] public def firstSuccess (k : ℕ) (h : List Bool) (b : Bool) : Bool :=
  decide (k ≤ h.length) && b

private abbrev factor (a : ℝ≥0) (b : Bool) : ℝ := if b then a else 1
private abbrev weight (r : List ℝ≥0) (w : Fin r.length → Bool) := ∏ i, factor (r.get i) (w i)
private abbrev total (r : List ℝ≥0) := (r.map (fun a : ℝ≥0 ↦ 1 + (a : ℝ))).prod
private abbrev score (r : List ℝ≥0) (g : List Bool → ℝ) := ∑ w, weight r w * g (List.ofFn w)
private abbrev payoff (rule : List Bool → Bool → Bool) (w : List Bool) : ℝ :=
  if wins rule w then 1 else 0
private abbrev earned (r : List ℝ≥0) (rule : List Bool → Bool → Bool) := score r (payoff rule)

private lemma positive (r : List ℝ≥0) : 0 < total r := by
  induction r with | nil => simp [total] | cons a t ih => exact mul_pos (by positivity) ih

private lemma score_cons (a : ℝ≥0) (r : List ℝ≥0) (g : List Bool → ℝ) :
    score (a :: r) g = score r (fun t ↦ g (false :: t)) + a * score r (fun t ↦ g (true :: t)) := by
  unfold score; simp only [List.length_cons]
  rw [← (Fin.consEquiv (fun _ : Fin (r.length + 1) ↦ Bool)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro w _ <;> change
    (∏ i : Fin (r.length + 1), factor ((a :: r).get i)
      ((Fin.cons _ w : Fin (r.length + 1) → Bool) i)) *
      g (List.ofFn (Fin.cons _ w)) = _ <;>
    rw [Fin.prod_univ_succ, List.ofFn_cons] <;> simp [factor, weight, mul_assoc]

private abbrev noneSeen (t : List Bool) : ℝ := if !t.contains true then 1 else 0
private lemma no_success (r : List ℝ≥0) : score r noneSeen = 1 := by
  induction r with
  | nil => simp [score, weight, noneSeen]
  | cons a t ih => rw [score_cons]; simpa [noneSeen, score] using ih

private lemma earned_cons (r : List ℝ≥0) (a : ℝ≥0) (rule : List Bool → Bool → Bool) :
    earned (a :: r) rule =
      (if rule [] false then 0 else earned r (fun h ↦ rule (false :: h))) +
      a * (if rule [] true then 1 else earned r (fun h ↦ rule (true :: h))) := by
  rw [earned, score_cons]
  have H := no_success r
  simp [score, noneSeen] at H
  cases hf : rule [] false <;> cases ht : rule [] true <;>
    simp [payoff, wins, hf, ht, earned, score, H]

private lemma denom (r : List ℝ≥0) : ∏ i : Fin r.length, (1 + (r.get i : ℝ)) = total r := by
  calc
    _ = (List.ofFn ((fun a : ℝ≥0 ↦ 1 + (a : ℝ)) ∘ r.get)).prod := (Fin.prod_ofFn _).symm
    _ = _ := by rw [← List.map_ofFn, List.ofFn_get]

private lemma prob_eq (r : List ℝ≥0) (rule : List Bool → Bool → Bool) :
    winProb r rule = earned r rule / total r := by
  classical
  let E := (univ : Finset (Fin r.length → Bool)).filter fun w ↦ wins rule (List.ofFn w) = true
  have hE : {w : Fin r.length → Bool | wins rule (List.ofFn w) = true} = ↑E := by ext; simp [E]
  have atom (a : ℝ≥0) (b : Bool) : (bernoulliMeasure true false (bias a)).real {b} =
      factor a b / (1 + a) := by
    cases b <;> simp [factor]
    field_simp; ring
  rw [winProb, hE, ← sum_measureReal_singleton]; unfold E; rw [sum_filter, earned, score, sum_div]
  refine sum_congr rfl fun w _ ↦ ?_
  by_cases h : wins rule (List.ofFn w) <;> simp only [payoff, h, ite_true, ite_false,
    Bool.false_eq_true, mul_one, mul_zero, zero_div]
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ i, ((bernoulliMeasure true false (bias (r.get i))) {(w i)}).toReal) = _
  simp_rw [← measureReal_def, atom]; rw [prod_div_distrib, denom]

private lemma first_now (r : List ℝ≥0) : earned r (firstSuccess 0) = r.sum := by
  induction r with
  | nil => simp [earned, score, payoff, wins]
  | cons a t ih =>
    rw [earned_cons]
    have eq (b : Bool) : (fun h ↦ firstSuccess 0 (b :: h)) = firstSuccess 0 := by
      funext h z; simp [firstSuccess]
    simp [firstSuccess, eq, ih, add_comm] at *

private lemma skip_step (a : ℝ≥0) (r : List ℝ≥0) (k : ℕ) :
    earned (a :: r) (firstSuccess (k + 1)) = (1 + a) * earned r (firstSuccess k) := by
  rw [earned_cons]
  have eq (b : Bool) : (fun h ↦ firstSuccess (k + 1) (b :: h)) = firstSuccess k := by
    funext h z; simp [firstSuccess]
  simp only [eq]; simp [firstSuccess, add_mul]

private abbrev best (r : List ℝ≥0) := earned r (firstSuccess (threshold r))
private lemma below {r : List ℝ≥0} (h : r.sum < 1) : threshold r = 0 := by
  cases r with
  | nil => rfl
  | cons a t =>
    have h' : t.sum < 1 := (le_add_self : t.sum ≤ a + t.sum).trans_lt h
    simp [threshold, not_le.2 h']

private lemma above {r : List ℝ≥0} (h : 1 ≤ r.sum) : 1 ≤ best r := by
  induction r with
  | nil => simp at h
  | cons a t ih =>
    by_cases ht : 1 ≤ t.sum
    · simpa only [best, threshold, ite_eq_left ht, skip_step] using
        one_le_mul_of_one_le_of_one_le (by simp : (1 : ℝ) ≤ 1 + a) (ih ht)
    · simpa only [best, threshold, ite_eq_right ht, first_now, NNReal.one_le_coe] using h

private lemma optimal (r : List ℝ≥0) (rule : List Bool → Bool → Bool) : earned r rule ≤ best r := by
  induction r generalizing rule with
  | nil => simp [best, earned, score, payoff, wins]
  | cons a t ih =>
    have h₀ := ih (fun h ↦ rule (false :: h))
    have h₁ := ih (fun h ↦ rule (true :: h))
    have hb : 0 ≤ best t := sum_nonneg fun w _ ↦ mul_nonneg
      (prod_nonneg fun i _ ↦ by dsimp [factor]; split <;> positivity)
      (by dsimp [payoff]; split <;> norm_num)
    rw [earned_cons]
    by_cases ht : 1 ≤ t.sum
    · have h := above ht
      change _ ≤ earned (a :: t) (firstSuccess (threshold (a :: t)))
      rw [threshold, ite_eq_left ht, skip_step, add_mul, one_mul]
      apply add_le_add _ (mul_le_mul_of_nonneg_left _ a.2)
      · split <;> assumption
      · split <;> assumption
    · have h := below (lt_of_not_ge ht)
      have hv : best t = t.sum := by rw [best, h, first_now]
      change _ ≤ earned (a :: t) (firstSuccess (threshold (a :: t)))
      rw [threshold, ite_eq_right ht, first_now, List.sum_cons, NNReal.coe_add, add_comm (a : ℝ)]
      apply add_le_add
      · split
        · exact t.sum.2
        · exact h₀.trans_eq hv
      · conv_rhs => rw [← mul_one (a : ℝ)]
        apply mul_le_mul_of_nonneg_left _ a.2
        split
        · exact le_rfl
        · exact (h₁.trans_eq hv).trans (by exact_mod_cast (lt_of_not_ge ht).le)

/-- **Bruss's odds theorem.**
Among all rules deciding from the outcomes already observed and the current trial, stopping
at the first success after the odds threshold maximizes the probability of stopping on the
last success. The independent trials may have different finite odds.

Source: F. T. Bruss, *Sum the odds to one and stop* (2000), as restated in his
*Odds-theorem and monotonicity* (2019), [§2, following (1), p. 27](https://wydawnictwa.ptm.org.pl/index.php/matematyka-stosowana/article/download/6481/5991#page=3),
for optimality of the threshold among stopping rules. -/
public theorem winProb_le_threshold (r : List ℝ≥0) (rule : List Bool → Bool → Bool) :
    winProb r rule ≤ winProb r (firstSuccess (threshold r)) := by
  rw [prob_eq, prob_eq]; exact div_le_div_of_nonneg_right (optimal r rule) (positive r).le

/-- **Exact win probability of the threshold rule.**
For the suffix starting at the threshold, the threshold rule's win probability (optimal by
`winProb_le_threshold`) is the sum of its
odds multiplied by the probability that all trials in that suffix fail. If the total odds
are below one, this uses the entire sequence.

Source: F. T. Bruss, *Sum the odds to one and stop* (2000), as restated in his
*Odds-theorem and monotonicity* (2019), [§2, equation (1) and the following paragraph, p. 27](https://wydawnictwa.ptm.org.pl/index.php/matematyka-stosowana/article/download/6481/5991#page=3),
for the optimal value as the suffix odds sum times the suffix failure probability. -/
public theorem winProb_threshold_eq (r : List ℝ≥0) :
    winProb r (firstSuccess (threshold r)) =
      let t := r.drop (threshold r)
      (t.sum : ℝ) / (t.map (fun a : ℝ≥0 ↦ 1 + (a : ℝ))).prod := by
  simp only [prob_eq]; induction r with
  | nil => simp [earned, score, payoff, wins]
  | cons a t ih =>
    by_cases ht : 1 ≤ t.sum
    · simp only [threshold, ite_eq_left ht, skip_step, List.drop_succ_cons]
      change (1 + (a : ℝ)) * _ / ((1 + a) * total t) = _
      rw [mul_div_mul_left _ _ (ne_of_gt (by positivity : 0 < 1 + (a : ℝ)))]; exact ih
    · simp only [threshold, ite_eq_right ht, first_now, List.drop_zero]

private lemma total_le_exp (r : List ℝ≥0) : total r ≤ Real.exp r.sum := by
  induction r with
  | nil => simp [total]
  | cons a t ih =>
    change (1 + (a : ℝ)) * total t ≤ Real.exp ((a : ℝ) + t.sum)
    rw [Real.exp_add]; apply mul_le_mul _ ih (positive t).le (Real.exp_pos _).le
    simpa [add_comm] using Real.add_one_le_exp (a : ℝ)

/-- **One-over-$e$ guarantee for the odds rule.**
If the total odds are at least one, the threshold rule's win probability (optimal by
`winProb_le_threshold`) is at least $1/e$.

Source: F. T. Bruss, *A note on bounds for the odds theorem of optimal stopping* (2003),
as reported in R. Dendievel, *New developments of the odds theorem*,
[§1, Remark, p. 3](https://arxiv.org/pdf/1212.1391v1#page=3), for the lower bound when the total odds are at least one. -/
public theorem exp_neg_one_le_winProb {r : List ℝ≥0} (h : 1 ≤ r.sum) :
    Real.exp (-1) ≤ winProb r (firstSuccess (threshold r)) := by
  rw [winProb_threshold_eq]; induction r with
  | nil => simp at h
  | cons a t ih =>
    by_cases ht : 1 ≤ t.sum
    · simpa only [threshold, ite_eq_left ht, List.drop_succ_cons] using ih ht
    · simp only [threshold, ite_eq_right ht, List.drop_zero, List.sum_cons, NNReal.coe_add]
      change Real.exp (-1) ≤ ((a : ℝ) + t.sum) / ((1 + a) * total t)
      have hlo : 1 ≤ (a : ℝ) + t.sum := by exact_mod_cast h
      have hhi : (t.sum : ℝ) < 1 := by exact_mod_cast lt_of_not_ge ht
      have hb : (2 - (t.sum : ℝ)) * total t ≤ Real.exp 1 := by
        calc
          _ ≤ Real.exp (1 - t.sum) * Real.exp t.sum :=
            mul_le_mul (by linarith [Real.add_one_le_exp (1 - (t.sum : ℝ))])
              (total_le_exp t) (positive t).le (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; ring_nf
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _)
        (mul_pos (by positivity) (positive t)), one_mul]
      calc
        _ ≤ (((a : ℝ) + t.sum) * (2 - t.sum)) * total t := by
          apply mul_le_mul_of_nonneg_right _ (positive t).le
          nlinarith [mul_nonneg (sub_nonneg.2 hhi.le) (sub_nonneg.2 hlo)]
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- **Equal-odds limit of the odds rule.**
For $n$ independent trials all having odds $1/n$, the threshold rule's win probability tends
to $1/e$ as $n \to \infty$.

Sources:
- F. T. Bruss, *A note on bounds for the odds theorem of optimal stopping* (2003), for the
  best possible uniform lower bound.
- R. Dendievel, *New developments of the odds theorem*, [§1, Remark, p. 3](https://arxiv.org/pdf/1212.1391v1#page=3),
  reports Bruss’s lower bound under the total-odds condition. The equal-odds limit here is
  computed from the exact value of the threshold rule. -/
public theorem tendsto_winProb_equal_odds :
    Tendsto (fun n : ℕ ↦ let r := List.replicate n (n : ℝ≥0)⁻¹
      winProb r (firstSuccess (threshold r))) atTop (𝓝 (Real.exp (-1))) := by
  rw [Real.exp_neg]
  refine ((Real.tendsto_one_add_div_pow_exp 1).inv₀ (Real.exp_pos _).ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let a : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0)⁻¹
  have htail : (List.replicate k a).sum < 1 := by
    rw [List.sum_replicate, nsmul_eq_mul]; dsimp only [a]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self k
  have hcut : threshold (List.replicate (k + 1) a) = 0 := by
    rw [List.replicate_succ, threshold, ite_eq_right (not_le.2 htail)]
  change _ = winProb (List.replicate (k + 1) a) _
  rw [winProb_threshold_eq, hcut, List.drop_zero]
  dsimp only
  rw [List.sum_replicate, List.map_replicate, List.prod_replicate, nsmul_eq_mul]
  dsimp [a]; simp [one_div, Nat.cast_add, show (k : ℝ) + 1 ≠ 0 by positivity]

end ProbabilityTheory.LastSuccess
