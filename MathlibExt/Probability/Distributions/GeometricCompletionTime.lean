/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The maximum of independent geometric waiting times

The coordinates count failures before success; the corresponding trial numbers start at one.
The maximum over no coordinates is zero. The binomial theorem sums the tail exactly, while a
geometric majorant split at `⌈log L / p⌉₊` gives a logarithmic upper bound.
-/

@[expose] public section

open Finset MeasureTheory Set

namespace ProbabilityTheory

/-- For `L` failure counts `w`, the last first-success trial is the maximum of the `w i + 1`.
For `L = 0` it is zero.

Sources: H. S. Wilf and W. J. Ewens, *There's plenty of time for evolution*,
PNAS 107 (2010), 22454–22456, §3 of arXiv:1010.5178; empty case derived here. -/
def geometricCompletionTime {L : ℕ} (w : Fin L → ℕ) : ℕ := univ.sup fun i => w i + 1

private theorem geometricMeasure_real_Iio {p : unitInterval} (hp : p ≠ 0) (t : ℕ) :
    (geometricMeasure p).real (Set.Iio t) = 1 - (1 - (p : ℝ)) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : Set.Iio (t + 1) = Set.Iio t ∪ {t} := by
      ext n
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
      omega
    rw [h, measureReal_union (by simp) (measurableSet_singleton t), ih,
      geometricMeasure_real_singleton hp, pow_succ]
    ring

/-- For `L` independent geometric failure counts with common success probability `0 < p ≤ 1`,
including `L = 0`, the probability that the last first success is after round `t : ℕ` is
`1 - (1 - (1 - p)^t)^L`.

Sources: Wilf and Ewens, *There's plenty of time for evolution*, PNAS 107 (2010),
22454–22456, §3 of arXiv:1010.5178 (complement of the displayed distribution function). -/
theorem measureReal_geometricCompletionTime_gt {p : unitInterval} (hp : p ≠ 0) (L t : ℕ) :
    (Measure.pi fun _ : Fin L => geometricMeasure p).real {w | t < geometricCompletionTime w} =
      1 - (1 - (1 - (p : ℝ)) ^ t) ^ L := by
  classical
  have hevent : {w : Fin L → ℕ | t < geometricCompletionTime w} =
      (Set.univ.pi fun _ => Set.Iio t)ᶜ := by
    ext w
    change t < geometricCompletionTime w ↔ ¬ w ∈ Set.univ.pi fun _ => Set.Iio t
    rw [lt_iff_not_ge]
    apply not_congr
    simp [geometricCompletionTime, Finset.sup_le_iff, Nat.succ_le_iff]
  rw [hevent, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => measurableSet_Iio),
    measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp [← measureReal_def, geometricMeasure_real_Iio hp]

private theorem binomial_tail (x : ℝ) (L : ℕ) :
    1 - (1 - x) ^ L = ∑ j ∈ range L, (-1 : ℝ) ^ j * L.choose (j + 1) * x ^ (j + 1) := by
  have h := add_pow (-x) (1 : ℝ) L
  rw [sum_range_succ'] at h
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at h
  rw [show 1 - x = -x + 1 by ring, h]
  rw [show (1 : ℝ) - ((∑ j ∈ range L, (-x) ^ (j + 1) * L.choose (j + 1)) + 1) =
    -∑ j ∈ range L, (-x) ^ (j + 1) * L.choose (j + 1) by ring, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show -x = (-1 : ℝ) * x by ring, mul_pow, pow_succ (-1 : ℝ)]
  ring

private theorem tail_hasSum {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (L : ℕ) :
    HasSum (fun t : ℕ => 1 - (1 - q ^ t) ^ L)
      (∑ j ∈ range L, (-1 : ℝ) ^ j * L.choose (j + 1) / (1 - q ^ (j + 1))) := by
  let a (j : ℕ) := (-1 : ℝ) ^ j * L.choose (j + 1)
  have hs (j : ℕ) : HasSum (fun t : ℕ => a j * (q ^ (j + 1)) ^ t)
      (a j / (1 - q ^ (j + 1))) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (pow_nonneg hq (j + 1))
        (pow_lt_one₀ hq hq' (Nat.succ_ne_zero j))).mul_left (a j)
  convert! (hasSum_sum (s := range L) fun j _ => hs j) using 1
  funext t
  rw [binomial_tail]
  refine sum_congr rfl fun j _ => ?_
  simp [a, ← pow_mul, Nat.mul_comm]

private theorem hasSum_tails_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (T : Ω → ℕ) (hm : Measurable T)
    (hs : Summable fun t : ℕ => μ.real {w | t < T w}) :
    HasSum (fun t : ℕ => μ.real {w | t < T w}) (∫ w, (T w : ℝ) ∂μ) := by
  classical
  let F (t : ℕ) := ({w | t < T w} : Set Ω).indicator (fun _ => (1 : ℝ))
  have hmeas (t : ℕ) : MeasurableSet {w | t < T w} := hm measurableSet_Ioi
  have hint (t : ℕ) : Integrable (F t) μ := (integrable_const _).indicator (hmeas t)
  have hval (t : ℕ) : (∫ w, F t w ∂μ) = μ.real {w | t < T w} := by
    simp [F, integral_indicator_const _ (hmeas t), Measure.real_def]
  have hn (t : ℕ) (w : Ω) : ‖F t w‖ = F t w := by
    by_cases h : t < T w <;> simp [F, h]
  have hsum := hasSum_integral_of_summable_integral_norm hint (by simpa only [hn, hval] using hs)
  have count (w : Ω) : ∑' t, F t w = T w := by
    rw [tsum_eq_sum (s := range (T w)) (fun t ht => by
      have h : ¬ t < T w := by simpa using ht
      simp [F, h])]
    calc ∑ t ∈ range (T w), F t w = ∑ _t ∈ range (T w), (1 : ℝ) :=
          sum_congr rfl fun t ht => by simp [F, mem_range.mp ht]
      _ = _ := by simp
  simpa only [count, hval] using hsum

/-- For `L` independent geometric failure counts with success probability `0 < p ≤ 1`, the
expectation of the last first-success trial is the sum over `t ≥ 0` of `1 - (1 - (1-p)^t)^L`;
the series converges. Both sides are zero for the empty family.

Sources: Wilf and Ewens, *There's plenty of time for evolution*, PNAS 107 (2010),
22454–22456, §3 of arXiv:1010.5178; tail-sum form derived here. -/
theorem hasSum_geometricCompletionTime {p : unitInterval} (hp : p ≠ 0) (L : ℕ) :
    HasSum (fun t : ℕ => 1 - (1 - (1 - (p : ℝ)) ^ t) ^ L)
      (∫ w : Fin L → ℕ, (geometricCompletionTime w : ℝ)
        ∂Measure.pi fun _ => geometricMeasure p) := by
  have hpos : 0 < (p : ℝ) := by grind
  have hs := (tail_hasSum (sub_nonneg.mpr p.2.2) (sub_lt_self 1 hpos) L).summable
  simpa only [measureReal_geometricCompletionTime_gt hp] using
    hasSum_tails_integral (μ := Measure.pi fun _ : Fin L => geometricMeasure p)
      geometricCompletionTime (measurable_of_countable _) (by
        simpa only [measureReal_geometricCompletionTime_gt hp] using hs)

/-- Given `L` independent geometric failure counts with common success probability `0 < p ≤ 1`,
the mean last first-success trial is the alternating binomial sum with denominators
`1 - (1-p)^k`, for `1 ≤ k ≤ L`. This includes the empty family and deterministic success.

Sources: Wilf and Ewens, *There's plenty of time for evolution*, PNAS 107 (2010),
22454–22456, arXiv:1010.5178, equation (2); general `p` and endpoints derived here. -/
theorem integral_geometricCompletionTime {p : unitInterval} (hp : p ≠ 0) (L : ℕ) :
    (∫ w : Fin L → ℕ, (geometricCompletionTime w : ℝ) ∂Measure.pi fun _ => geometricMeasure p) =
      ∑ j ∈ range L, (-1 : ℝ) ^ j * L.choose (j + 1) / (1 - (1 - (p : ℝ)) ^ (j + 1)) := by
  have hpos : 0 < (p : ℝ) := by grind
  exact (hasSum_geometricCompletionTime hp L).unique
    (tail_hasSum (sub_nonneg.mpr p.2.2) (sub_lt_self 1 hpos) L)

private theorem tail_le_mul (L : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 - (1 - x) ^ L ≤ L * x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h1)
      (sub_le_self 1 hx) (n := L)))]

/-- For `L ≥ 1` independent geometric failure counts with common success probability `0 < p ≤ 1`,
the expected last first-success trial is at most `⌈log L / p⌉ + 1/p`.

Sources: derived here from the tail distribution in Wilf and Ewens, *There's plenty of time for
 evolution*, PNAS 107 (2010), 22454–22456, §3 of arXiv:1010.5178. -/
theorem integral_geometricCompletionTime_le {p : unitInterval} (hp : p ≠ 0) {L : ℕ} (hL : 0 < L) :
    (∫ w : Fin L → ℕ, (geometricCompletionTime w : ℝ) ∂Measure.pi fun _ => geometricMeasure p) ≤
      (⌈Real.log L / (p : ℝ)⌉₊ : ℝ) + (p : ℝ)⁻¹ := by
  let n := ⌈Real.log L / (p : ℝ)⌉₊
  let q : ℝ := 1 - p
  let f (t : ℕ) := 1 - (1 - q ^ t) ^ L
  have hp' : 0 < (p : ℝ) := by grind
  have hq : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hq' : q < 1 := sub_lt_self 1 hp'
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hn : Real.log L ≤ (n : ℝ) * p := (div_le_iff₀ hp').mp (Nat.le_ceil _)
  have hsmall : (L : ℝ) * q ^ n ≤ 1 := by
    have hpow : q ^ n ≤ Real.exp (-(Real.log L)) := calc
      q ^ n ≤ (Real.exp (-(p : ℝ))) ^ n := by
        apply pow_le_pow_left₀ hq _ n
        linarith [Real.add_one_le_exp (-(p : ℝ))]
      _ = Real.exp ((n : ℝ) * -(p : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log hL'] at hpow
    calc (L : ℝ) * q ^ n ≤ L * (L : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hL'.ne'
  have hgeom := (hasSum_geometric_of_lt_one hq hq').summable
  have hf : HasSum f _ := hasSum_geometricCompletionTime hp L
  rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add n]
  apply add_le_add
  · calc ∑ t ∈ range n, f t ≤ ∑ _t ∈ range n, (1 : ℝ) := by
           refine sum_le_sum fun t _ => sub_le_self _ (pow_nonneg ?_ _)
           exact sub_nonneg.mpr (pow_le_one₀ hq hq'.le)
         _ = _ := by simp [n]
  · calc ∑' t, f (t + n) ≤ ∑' t : ℕ, q ^ t := by
           refine ((summable_nat_add_iff n).mpr hf.summable).tsum_le_tsum (fun t => ?_) hgeom
           calc f (t + n) ≤ L * q ^ (t + n) :=
                  tail_le_mul L (pow_nonneg hq _) (pow_le_one₀ hq hq'.le)
                _ = ((L : ℝ) * q ^ n) * q ^ t := by rw [pow_add]; ring
                _ ≤ 1 * q ^ t := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hq _)
                _ = _ := one_mul _
         _ = _ := by rw [tsum_geometric_of_lt_one hq hq']; simp [q]

end ProbabilityTheory
