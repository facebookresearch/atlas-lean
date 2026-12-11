/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.RewardIteration
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.List.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extinction under binomial catastrophes on a binary tree

The state is the sorted list of positive colony sizes, not just the number of colonies.
A colony of size `i` gains an individual at rate `l` and collapses at rate one.
Each individual dies with probability `1-p`, or goes to either daughter site with
probability `p/2` each. Only one individual founds a colony at each occupied site.
Different parents have disjoint daughter sites. Thus, at a collapse, we remove that
parent and insert zero, one or two colonies of size one. In particular the number of
children depends on the parent size *at the time of its collapse*.

We compare the expected time in this process to the expression in Theorem 2.3(i) of
Duque, Junior, Machado and Roldán-Correa (2023). The numerical certificate uses no
simulation or floating-point arithmetic.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace BinomialCatastrophe

noncomputable section

/-- For any real `p` and `n ≥ 0`, the polynomial weights of zero, one or two occupied sites.
They start at `(1,0,0)`; a further individual sends `(a,b,c)` to
`((1-p)a, pa + (1-p/2)b, (p/2)b + c)`. For `0 ≤ p ≤ 1` these are the probabilities for two
uniformly chosen daughter sites and individual retention probability `p`.

Sources: derived from Duque et al., J. Stat. Mech. (2023) 103501, §§2.1, 2.3,
https://doi.org/10.1088/1742-5468/acf8bc. -/
def weights (p : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | n + 1 =>
    let (a, b, c) := weights p n
    ((1 - p) * a, p * a + (1 - p / 2) * b, p / 2 * b + c)

/-- For real `l,p` and a real continuation value `v` on lists of sizes, sum successor values
weighted by event rates, over the as-yet-unvisited colonies in the last argument. `pre` is the
reversed visited prefix. For each size `i`, retaining the remaining list `t`, add `l` times
the value with `i+1` inserted and the three collapse weights times the values with zero, one,
or two singletons prepended. The empty suffix contributes zero. The terms have the event-rate
interpretation on sorted positive sizes when `l ≥ 0` and `0 ≤ p ≤ 1`.

Sources: first-event decomposition derived from Duque et al., J. Stat. Mech. (2023) 103501,
§2.3, https://doi.org/10.1088/1742-5468/acf8bc. -/
def rates (l p : ℝ) (v : List ℕ → ℝ) (pre : List ℕ) : List ℕ → ℝ
  | [] => 0
  | i :: s =>
    let t := pre.reverse ++ s
    let (a, b, c) := weights p i
    l * v (t.orderedInsert (· ≤ ·) (i + 1)) + a * v t + b * v (1 :: t) +
      c * v (1 :: 1 :: t) + rates l p v (i :: pre) s

/-- For any real `l` and a list of `k` colony sizes, the reciprocal of `(1+l)k`, with
reciprocal zero at zero. For `l ≥ 0` and `k > 0` this is the mean wait for an event; the
empty configuration accumulates no further time.

Sources: independent growth and collapse clocks in Duque et al., J. Stat. Mech. (2023) 103501,
§2.3, https://doi.org/10.1088/1742-5468/acf8bc. -/
def hold (l : ℝ) (s : List ℕ) : ℝ := ((1 + l) * s.length)⁻¹

/-- For real `l,p` and a real value function on lists of colony sizes, the weighted sum of
all successor values divided by `(1+l)` times the number of colonies, zero on the empty list.
For sorted positive sizes, `l ≥ 0` and `0 ≤ p ≤ 1`, this is the expected value just after the
next event, with reward stopped on extinction.

Sources: first-event decomposition derived from Duque et al., J. Stat. Mech. (2023) 103501,
§2.3, https://doi.org/10.1088/1742-5468/acf8bc. -/
def continuation (l p : ℝ) (v : List ℕ → ℝ) (s : List ℕ) : ℝ :=
  hold l s * rates l p v [] s

/-- For birth rate `l ≥ 0` and individual retention probability `0 ≤ p ≤ 1`, the mean time
until no colony remains on the rooted binary tree, starting from one individual. It is the
supremum of the expected time accumulated through the first `n` events, with time stopped on
extinction. At `k > 0` colonies the mean wait is `1 / ((1 + l) k)`; each colony contributes a
birth at rate `l` or a catastrophe at rate `1`. At a catastrophe each individual independently
chooses death or either daughter with probabilities `1-p, p/2, p/2`; each occupied daughter
receives one founder. At zero colonies both the wait and continuation reward are zero.

Sources: F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, *Extinction time in growth
models subject to binomial catastrophes*, J. Stat. Mech. (2023) 103501, §§2.1, 2.3,
https://doi.org/10.1088/1742-5468/acf8bc. First-event occupation representation derived here. -/
noncomputable def binaryTreeMean (l : ℝ≥0) (p : Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal ((fun (v : List ℕ → ℝ) s => hold l s + continuation l p v s)^[n]
    (fun _ => 0) [1])

private lemma weights_nonneg (i : ℕ) :
    0 ≤ (weights (1 / 2) i).1 ∧ 0 ≤ (weights (1 / 2) i).2.1 ∧ 0 ≤ (weights (1 / 2) i).2.2 := by
  induction i with
  | zero => norm_num [weights]
  | succ i ih =>
    rcases ih with ⟨ha, hb, hc⟩
    dsimp [weights]
    constructor
    · exact mul_nonneg (by norm_num) ha
    constructor
    · exact add_nonneg (mul_nonneg (by norm_num) ha) (mul_nonneg (by norm_num) hb)
    · exact add_nonneg (mul_nonneg (by norm_num) hb) hc

private lemma rates_mono {v w : List ℕ → ℝ} (h : v ≤ w) (pre s : List ℕ) :
    rates (1 / 32) (1 / 2) v pre s ≤ rates (1 / 32) (1 / 2) w pre s := by
  induction s generalizing pre with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨ha, hb, hc⟩ := weights_nonneg i
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (h _) (by norm_num)) (mul_le_mul_of_nonneg_left (h _) ha))
      (mul_le_mul_of_nonneg_left (h _) hb)) (mul_le_mul_of_nonneg_left (h _) hc)) (ih _)

private lemma continuation_mono : Monotone (continuation (1 / 32) (1 / 2)) := by
  intro v w h s
  exact mul_le_mul_of_nonneg_left (rates_mono h [] s) (by unfold hold; positivity)

private lemma rates_scale (l p c : ℝ) (v : List ℕ → ℝ) (pre s : List ℕ) :
    rates l p (fun j => c * v j) pre s = c * rates l p v pre s := by
  induction s generalizing pre with
  | nil => simp [rates]
  | cons i s ih => dsimp only [rates]; rw [ih]; ring

private lemma continuation_scale (l p c : ℝ) (v : List ℕ → ℝ) (s : List ℕ) :
    continuation l p (fun j => c * v j) s = c * continuation l p v s := by
  unfold continuation
  rw [rates_scale]
  ring

private def states : List (List ℕ) :=
  [[1], [1,1], [2], [1,1,1], [1,2], [3], [1,1,1,1], [1,1,2], [1,3], [2,2], [4]]

private def value : List ℕ → ℝ
  | [1] => 159332 / 78125
  | [1,1] => 15330803 / 5000000
  | [2] => 417293 / 156250
  | [1,1,1] => 37407311 / 10000000
  | [1,2] => 3493553 / 1000000
  | [3] => 240522 / 78125
  | [1,1,1,1] => 39912759 / 10000000
  | [1,1,2] => 38672041 / 10000000
  | [1,3] => 36268061 / 10000000
  | [2,2] => 37183413 / 10000000
  | [4] => 32515373 / 10000000
  | _ => 0

private def cert (s : List ℕ) : ℝ := if s ∈ states then value s else 0

private lemma table_checks (s : List ℕ) (hs : s ∈ states) :
    0 ≤ cert s ∧ cert s ≤ hold (1 / 32) s + continuation (1 / 32) (1 / 2) cert s ∧
      (1 - 19 / 20) * cert s ≤ hold (1 / 32) s := by
  simp only [states, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h <;> subst s <;>
    norm_num [cert, value, states, hold, continuation, rates, weights, List.reverse_cons]

private lemma cert_nonneg (s : List ℕ) : 0 ≤ cert s := by
  by_cases h : s ∈ states
  · exact (table_checks s h).1
  · simp [cert, h]

private lemma continuation_zero (s : List ℕ) :
    continuation (1 / 32) (1 / 2) (fun _ => 0) s = 0 := by
  simpa using continuation_scale (1 / 32) (1 / 2) 0 (fun _ => 0) s

/-- In the two-child model with birth rate `1/32`, unit catastrophe rate, retention probability
`1/2` and one founder, the mean extinction time is strictly larger than `724/355`. The
certificate counts only the first 270 events and uses test values supported on configurations
with at most four individuals. Neither truncation can increase the expected time.

Sources: derived here for the dynamics of Duque et al., J. Stat. Mech. (2023) 103501, §2.3,
https://doi.org/10.1088/1742-5468/acf8bc. -/
theorem lower_lt_binaryTreeMean : ENNReal.ofReal (724 / 355) <
    binaryTreeMean (1 / 32) ⟨1 / 2, by constructor <;> norm_num⟩ := by
  have hw (s : List ℕ) : cert s ≤ hold (1 / 32) s + continuation (1 / 32) (1 / 2) cert s := by
    by_cases h : s ∈ states
    · exact (table_checks s h).2.1
    · have hm := continuation_mono (a := fun _ => 0) (b := cert) cert_nonneg s
      rw [continuation_zero] at hm
      rw [cert, ite_eq_right h]
      exact add_nonneg (by unfold hold; positivity) hm
  have hr (s : List ℕ) : (1 - 19 / 20) * cert s ≤ hold (1 / 32) s := by
    by_cases h : s ∈ states
    · exact (table_checks s h).2.2
    · rw [cert, ite_eq_right h, mul_zero]; unfold hold; positivity
  have hn := ProbabilityTheory.one_sub_pow_mul_le_reward_iterate _ continuation_mono
    (fun c _ v s => continuation_scale _ _ c v s) _ cert (d := 19 / 20) (by norm_num) (by norm_num)
    hw hr 270 [1]
  have hp : (19 / 20 : ℝ) ^ 270 ≤ (1 / 2 : ℝ) ^ 18 := by
    rw [show 270 = 15 * 18 by decide, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) 18
  have ht : (724 / 355 : ℝ) < (1 - (19 / 20 : ℝ) ^ 270) * cert [1] := by
    have hv : cert [1] = 159332 / 78125 := by norm_num [cert, states, value]
    rw [hv]
    calc
      (724 / 355 : ℝ) < (1 - (1 / 2 : ℝ) ^ 18) * (159332 / 78125) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1) (by norm_num)
  have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 724 / 355)).2
    (ht.trans_le hn)
  unfold binaryTreeMean
  refine lt_of_lt_of_le ?_ (le_iSup _ 270)
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hlt

/-- At `l = 1/32` and `p = 1/2` (strictly below `2/(l+2)`), the expression in Theorem 2.3(i)
reduces to `(2795/11) log(1376/1365)` and is strictly below the binary-tree mean for the
size-dependent collapse law, starting with one individual. Both inequalities use exact bounds.

Sources: Duque et al., J. Stat. Mech. (2023) 103501, Theorem 2.3(i),
https://doi.org/10.1088/1742-5468/acf8bc, for the expression being compared; the strict
inequality for the growth process in §2.3 is derived here. -/
theorem logarithmic_expression_lt_binaryTreeMean :
    ENNReal.ofReal ((2795 / 11) * Real.log (1376 / 1365)) <
      binaryTreeMean (1 / 32) ⟨1 / 2, by constructor <;> norm_num⟩ := by
  have he := Real.sum_le_exp_of_nonneg (x := 7964 / 992225) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hl : Real.log (1376 / 1365) < 7964 / 992225 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    calc
      (1376 / 1365 : ℝ) < 2954184220106518447 / 2930567645614171875 := by norm_num
      _ ≤ _ := he
  exact (ENNReal.ofReal_le_ofReal (by linarith only [hl] :
    (2795 / 11) * Real.log (1376 / 1365) ≤ 724 / 355)).trans_lt lower_lt_binaryTreeMean

end

end BinomialCatastrophe
