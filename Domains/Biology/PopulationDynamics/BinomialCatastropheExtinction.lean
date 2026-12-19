/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.RewardIteration
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.Gamma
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

/-- For birth rate `l ≥ 0` and individual retention probability `0 ≤ p ≤ 1`, the first-event
occupation value for one founder on the rooted binary tree: the supremum over `n` of the
nonnegative parts of the `n`-step reward approximations. The path-space comparison at
`l = 1/32, p = 1/2` is proved below; this definition assumes no general hitting-time identity.
At `k > 0` colonies the mean wait is `1 / ((1 + l) k)`; each colony contributes a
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
`1/2` and one founder, the first-event occupation value is strictly larger than `724/355`. The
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
reduces to `(2795/11) log(1376/1365)` and is strictly below the first-event occupation value
for the size-dependent collapse law, starting with one individual. The bounds are exact.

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

/-! ### The first empty configuration on the jump–hold path -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ => trivial⟩

private abbrev Step := ((List ℕ → List ℕ) × ℝ)
private abbrev Steps := ℕ → Step

/-- Unnormalized successor measure at the counterexample parameters. For each unvisited colony
in the suffix, add the four point masses for one birth and the three collapse outcomes,
weighted by their event rates. The first list is the reversed prefix already visited.

Sources: first-event decomposition derived from Duque et al., arXiv:2302.02826v4, §2.3. -/
def eventMass (pre : List ℕ) : List ℕ → Measure (List ℕ)
  | [] => 0
  | i :: s =>
    let t := pre.reverse ++ s
    let (a, b, c) := weights (1 / 2) i
    ENNReal.ofReal (1 / 32) • Measure.dirac (t.orderedInsert (· ≤ ·) (i + 1)) +
      ENNReal.ofReal a • Measure.dirac t + ENNReal.ofReal b • Measure.dirac (1 :: t) +
      ENNReal.ofReal c • Measure.dirac (1 :: 1 :: t) + eventMass (i :: pre) s

private lemma weights_sum (i : ℕ) :
    (weights (1 / 2) i).1 + (weights (1 / 2) i).2.1 + (weights (1 / 2) i).2.2 = 1 := by
  induction i with
  | zero => norm_num [weights]
  | succ i ih => dsimp [weights]; linarith

private lemma rates_one (pre s : List ℕ) :
    rates (1 / 32) (1 / 2) (fun _ => 1) pre s = (1 + 1 / 32) * s.length := by
  induction s generalizing pre with
  | nil => simp [rates]
  | cons i s ih =>
    simp only [rates, mul_one, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [weights_sum i]

private lemma rates_nonneg {v : List ℕ → ℝ} (hv : ∀ t, 0 ≤ v t) (pre s : List ℕ) :
    0 ≤ rates (1 / 32) (1 / 2) v pre s := by
  induction s generalizing pre with
  | nil => simp [rates]
  | cons i s ih =>
    obtain ⟨ha, hb, hc⟩ := weights_nonneg i
    dsimp only [rates]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (hv _)) (mul_nonneg ha (hv _)))
      (mul_nonneg hb (hv _))) (mul_nonneg hc (hv _))) (ih _)

private lemma lintegral_eventMass {v : List ℕ → ℝ} (hv : ∀ t, 0 ≤ v t) (pre s : List ℕ) :
    ∫⁻ t, ENNReal.ofReal (v t) ∂eventMass pre s =
      ENNReal.ofReal (rates (1 / 32) (1 / 2) v pre s) := by
  induction s generalizing pre with
  | nil => simp [eventMass, rates]
  | cons i s ih =>
    obtain ⟨ha, hb, hc⟩ := weights_nonneg i
    have ht := rates_nonneg hv (i :: pre) s
    have h₁ := hv ((pre.reverse ++ s).orderedInsert (· ≤ ·) (i + 1))
    have h₂ := hv (pre.reverse ++ s)
    have h₃ := hv (1 :: (pre.reverse ++ s))
    have h₄ := hv (1 :: 1 :: (pre.reverse ++ s))
    simp only [eventMass, rates, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac, ih]
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul]

/-- The probability measure of the next configuration: normalize the event masses by the mean
holding time at nonempty states and put a point mass at the empty state at extinction.

Sources: derived from Duque et al., arXiv:2302.02826v4, §2.3. -/
def nextLaw (s : List ℕ) : Measure (List ℕ) :=
  if s = [] then Measure.dirac [] else ENNReal.ofReal (hold (1 / 32) s) • eventMass [] s

/-- The normalized event law has total mass one, including at the absorbing empty state.

Sources: derived here by summing the birth and collapse rates of all colonies. -/
instance nextLaw_isProbabilityMeasure (s : List ℕ) : IsProbabilityMeasure (nextLaw s) := by
  constructor
  by_cases h : s = []
  · simp [nextLaw, h]
  have hm := lintegral_eventMass (v := fun _ => 1) (fun _ => zero_le_one) [] s
  simp only [ENNReal.ofReal_one, lintegral_const, one_mul, rates_one] at hm
  have hlen : 0 < s.length := List.length_pos_iff.mpr h
  have hpos : 0 < (1 + 1 / 32 : ℝ) * s.length := by positivity
  rw [nextLaw, ite_eq_right h, smul_apply, smul_eq_mul, hm, hold,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- At birth rate `1/32` and retention `1/2`, the next configuration after one event: each
colony contributes birth rate `1/32` and collapse rates equal to the three occupancy weights at
its current size. Divide by `(1 + 1/32) k` for `k` live colonies; the empty state is absorbing.

Sources: derived from the event rules in Duque et al., arXiv:2302.02826v4, §§2.1, 2.3. -/
def binaryJumpLaw (s : List ℕ) : PMF (List ℕ) := (nextLaw s).toPMF

private lemma lintegral_jump {v : List ℕ → ℝ} (hv : ∀ t, 0 ≤ v t) {s : List ℕ} (hs : s ≠ []) :
    ∫⁻ t, ENNReal.ofReal (v t) ∂(binaryJumpLaw s).toMeasure =
      ENNReal.ofReal (continuation (1 / 32) (1 / 2) v s) := by
  rw [binaryJumpLaw, Measure.toPMF_toMeasure, nextLaw, ite_eq_right hs, lintegral_smul_measure,
    smul_eq_mul, lintegral_eventMass hv, continuation,
    ENNReal.ofReal_mul (by unfold hold; positivity)]

/-- Elapsed time through `n` events from the given state, stopping at its first empty
configuration. Add the positive part of each successive clock times the current mean holding
time; the zeroth horizon and the empty initial state contribute zero.

Sources: jump–hold construction for Duque et al., arXiv:2302.02826v4, §2.3. -/
def stoppedTime : ℕ → List ℕ → (ℕ → (List ℕ → List ℕ) × ℝ) → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, s, ω => if s = [] then 0 else
      ENNReal.ofReal (hold (1 / 32) s) * ENNReal.ofReal (ω 0).2 +
        stoppedTime n ((ω 0).1 s) (ctmcShift 1 ω)

/-- Starting with one founder, the first time when no colony remains. Take the infimum of
arrival times at empty configurations, or infinity if there is no such event. Up to the first
empty state, each arrival adds an independent unit exponential clock scaled by the reciprocal
of `(1 + 1/32) k` for the current `k` colonies. The random successor maps and clocks have law
`JumpHold.inputMeasure binaryJumpLaw`. The extension to off-law negative clock draws uses zero.

Sources: Duque et al., arXiv:2302.02826v4, §2.3; jump–hold construction: J. R. Norris,
*Markov Chains* (1997), §2.6. -/
def binaryExtinctionTime (ω : ℕ → (List ℕ → List ℕ) × ℝ) : ℝ≥0∞ :=
  ⨅ n : ℕ, if ctmcJumpChain [1] ω n = [] then stoppedTime n [1] ω else ⊤

private lemma stopped_nil (n : ℕ) (ω : Steps) : stoppedTime n [] ω = 0 := by
  cases n <;> simp [stoppedTime]

private lemma stopped_le_at_hit (m n : ℕ) (s : List ℕ) (ω : Steps)
    (h : ctmcJumpChain s ω m = []) : stoppedTime n s ω ≤ stoppedTime m s ω := by
  induction m generalizing n s ω with
  | zero => change s = [] at h; simp [h, stopped_nil]
  | succ m ih =>
    by_cases hs : s = []
    · simp [hs, stopped_nil]
    rw [JumpHold.ctmcJumpChain_succ_eq] at h
    cases n with
    | zero => exact bot_le
    | succ n =>
      simp only [stoppedTime, ite_eq_right hs]
      exact add_le_add le_rfl (ih n _ _ h)

private lemma measurable_tail : Measurable (ctmcShift (ι := List ℕ) 1) :=
  Measurable.of_eval fun j => measurable_pi_apply (1 + j)

private lemma measurable_stopped (n : ℕ) (s : List ℕ) : Measurable (stoppedTime n s) := by
  induction n generalizing s with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases hs : s = []
    · subst s; simpa only [funext (stopped_nil (n + 1))] using
        (measurable_const : Measurable (fun _ : Steps => (0 : ℝ≥0∞)))
    simp only [stoppedTime, ite_eq_right hs]
    exact (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_pi_apply 0).snd)).add
      ((measurable_from_prod_countable_right
        (f := fun z : List ℕ × Steps => stoppedTime n z.1 z.2) ih).comp
        (((measurable_pi_apply s).comp (measurable_pi_apply 0).fst).prodMk measurable_tail))

private lemma measurable_chain (s : List ℕ) (n : ℕ) :
    Measurable fun ω : Steps => ctmcJumpChain s ω n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_from_prod_countable_right
      (f := fun z : List ℕ × (List ℕ → List ℕ) => z.2 z.1) (fun j => measurable_pi_apply j)).comp
      (ih.prodMk (measurable_pi_apply n).fst)

/-- The first arrival time at the empty configuration is a measurable extended nonnegative
random variable on the successor-map and exponential-clock sample space.

Sources: derived here from its countable first-hitting-time representation. -/
@[fun_prop] theorem measurable_binaryExtinctionTime : Measurable binaryExtinctionTime := by
  apply Measurable.iInf
  intro n
  exact Measurable.ite (measurable_chain [1] n (measurableSet_singleton []))
    (measurable_stopped n [1]) measurable_const

private abbrev reward (n : ℕ) :=
  (fun (v : List ℕ → ℝ) s => hold (1 / 32) s + continuation (1 / 32) (1 / 2) v s)^[n] (fun _ => 0)

private lemma reward_nonneg (n : ℕ) (s : List ℕ) : 0 ≤ reward n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [reward, Function.iterate_succ_apply']
    exact add_nonneg (by unfold hold; positivity)
      (mul_nonneg (by unfold hold; positivity) (rates_nonneg ih [] s))

private lemma clock_mean : ∫⁻ x, ENNReal.ofReal x ∂expMeasure 1 = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => x)
    (integrable_id_expMeasure one_pos) (ae_nonneg_gammaMeasure 1 1), integral_id_expMeasure one_pos]
  simp

private lemma lintegral_stopped (n : ℕ) (s : List ℕ) :
    ∫⁻ ω, stoppedTime n s ω ∂JumpHold.inputMeasure binaryJumpLaw = ENNReal.ofReal (reward n s) := by
  let μ := JumpHold.inputMeasure binaryJumpLaw
  let ν := JumpHold.stepMeasure binaryJumpLaw
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  induction n generalizing s with
  | zero => simp [stoppedTime, reward]
  | succ n ih =>
    by_cases hs : s = []
    · subst s; simp [stopped_nil, reward, Function.iterate_succ_apply', hold, continuation, rates]
    let F := fun z : Step × Steps => stoppedTime n (z.1.1 s) z.2
    have hF : Measurable F := by
      let g (z : Step × Steps) : List ℕ × Steps := (z.1.1 s, z.2)
      have hg' : Measurable g := ((measurable_pi_apply s).comp measurable_fst.fst).prodMk
        measurable_snd
      exact (measurable_from_prod_countable_right
        (f := fun z : List ℕ × Steps => stoppedTime n z.1 z.2) (measurable_stopped n)).comp hg'
    have hg : Measurable fun ω : Steps => (ω 0, ctmcShift 1 ω) :=
      (measurable_pi_apply 0).prodMk measurable_tail
    have hm : μ.map (fun ω => (ω 0, ctmcShift 1 ω)) = ν.prod μ := ctmc_map_first_infinitePi ν
    have hx : μ.map (fun ω => (ω 0).2) = expMeasure 1 := by
      apply ctmc_map_clock_infinitePi ν _ 0
      simp [ν, JumpHold.stepMeasure, Measure.map_snd_prod]
    have hwait : ∫⁻ ω, ENNReal.ofReal (ω 0).2 ∂μ = 1 := by
      rw [← lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply 0).snd, hx, clock_mean]
    have hnext : ∫⁻ ω, F (ω 0, ctmcShift 1 ω) ∂μ =
        ENNReal.ofReal (continuation (1 / 32) (1 / 2) (reward n) s) := by
      rw [← lintegral_map hF hg, hm, lintegral_prod _ hF.aemeasurable]
      change (∫⁻ a : Step, ∫⁻ ω, stoppedTime n (a.1 s) ω ∂μ ∂ν) = _
      simp_rw [show ∀ j, (∫⁻ ω, stoppedTime n j ω ∂μ) = ENNReal.ofReal (reward n j) from ih]
      have heval : ν.map (fun a : Step => a.1 s) = (binaryJumpLaw s).toMeasure := by
        change (JumpHold.stepMeasure binaryJumpLaw).map ((fun f => f s) ∘ Prod.fst) = _
        rw [← Measure.map_map (measurable_pi_apply s) measurable_fst, JumpHold.stepMeasure,
          Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
      rw [← lintegral_map (Measurable.of_discrete (f := fun j => ENNReal.ofReal (reward n j)))
        ((measurable_pi_apply s).comp measurable_fst), heval, lintegral_jump (reward_nonneg n) hs]
    have hclock : Measurable fun ω : Steps => ENNReal.ofReal (ω 0).2 :=
      ENNReal.measurable_ofReal.comp (measurable_pi_apply 0).snd
    have hw : Measurable fun ω : Steps => ENNReal.ofReal (hold (1 / 32) s) *
        ENNReal.ofReal (ω 0).2 := measurable_const.mul hclock
    change (∫⁻ ω, stoppedTime (n + 1) s ω ∂μ) = _
    simp only [stoppedTime, ite_eq_right hs]
    change (∫⁻ ω, ENNReal.ofReal (hold (1 / 32) s) * ENNReal.ofReal (ω 0).2 +
      F (ω 0, ctmcShift 1 ω) ∂μ) = _
    rw [lintegral_add_left hw, lintegral_const_mul _ hclock, hwait, mul_one, hnext]
    rw [show reward (n + 1) s = hold (1 / 32) s + continuation (1 / 32) (1 / 2) (reward n) s by
      unfold reward; rw [Function.iterate_succ_apply']]
    exact (ENNReal.ofReal_add (by unfold hold; positivity)
      (mul_nonneg (by unfold hold; positivity) (rates_nonneg (reward_nonneg n) [] s))).symm

/-- For a single founder at `λ = 1/32, p = 1/2`, the integral of the first arrival time at the
empty configuration against the independent jump-map and exponential-clock inputs. The value
is in the extended nonnegative reals and does not assume almost-sure extinction.

Sources: Duque et al., arXiv:2302.02826v4, §2.3; constructed here from the event rules. -/
def meanExtinctionTime : ℝ≥0∞ :=
  ∫⁻ ω, binaryExtinctionTime ω ∂JumpHold.inputMeasure binaryJumpLaw

/-- For the binary process starting from one founder at `λ = 1/32` and `p = 1/2`, the expected
time through the first `n` events, stopped on extinction, is at most the expected first arrival
time at the empty configuration. This includes `n = 270` and allows an infinite extinction time.

Sources: derived here from the jump–hold construction for Duque et al., arXiv:2302.02826v4,
§2.3, by integrating the pathwise inequality against the explicit law of jumps and clocks. -/
theorem reward_iterate_le_meanExtinctionTime (n : ℕ) :
    ENNReal.ofReal ((fun (v : List ℕ → ℝ) s =>
      hold (1 / 32) s + continuation (1 / 32) (1 / 2) v s)^[n] (fun _ => 0) [1]) ≤
        meanExtinctionTime := by
  rw [← lintegral_stopped n [1]]
  refine lintegral_mono fun ω => le_iInf fun m => ?_
  split_ifs with h
  · exact stopped_le_at_hit m n [1] ω h
  · exact le_top

/-- In the binary-dispersion process at `λ = 1/32, p = 1/2`, the logarithmic expression in
Theorem 2.3(i) is strictly less than the expectation of the first hitting time of the empty
configuration on the jump–hold path space, starting from one individual.

Sources: Duque et al., arXiv:2302.02826v4, §2.3 and Theorem 2.3(i) for the model and
expression; the strict inequality is derived here. -/
theorem logarithmic_expression_lt_meanExtinctionTime :
    ENNReal.ofReal ((2795 / 11) * Real.log (1376 / 1365)) < meanExtinctionTime := by
  refine logarithmic_expression_lt_binaryTreeMean.trans_le ?_
  unfold binaryTreeMean
  exact iSup_le fun n => by simpa using reward_iterate_le_meanExtinctionTime n

end

end BinomialCatastrophe
