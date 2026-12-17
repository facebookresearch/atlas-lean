/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import MathlibExt.InformationTheory.BinaryRelativeEntropyBinaryRelativeEntropySpec

/-! # A relative-entropy tail bound for a Bernoulli posterior -/

@[expose] public section

namespace ProbabilityTheory

open Finset MeasureTheory Real Set InformationTheory

private lemma lowerMass_eq (n k : ℕ) (h : k ≤ n + 1) (p : ℝ) :
    1 - binomTail n k p =
      ∑ j ∈ range k, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
  induction k with
  | zero => simp [binomTail_zero]
  | succ k ih =>
    rw [sum_range_succ, ← ih (by omega)]
    linarith [binomTail_eq_mass_add_of_le (n := n) (k := k) (by omega) p]

private lemma tiltedMass_le (n j : ℕ) (hjn : j ≤ n) {x y : ℝ} (hx : 0 < x)
    (hxy : x < y) (hy : y < 1) (hj : (j : ℝ) ≤ n * x) :
    (n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j) ≤
      exp (-(n : ℝ) * (x * log (x / y) + (1 - x) * log ((1 - x) / (1 - y)))) *
        ((n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)) := by
  have hx1 := hxy.trans hy
  have hy0 := hx.trans hxy
  have hA := log_nonneg ((one_le_div hx).2 hxy.le)
  have hB := log_nonpos (div_nonneg (by linarith) (by linarith))
    ((div_le_one (sub_pos.mpr hx1)).2 (by linarith : 1 - y ≤ 1 - x))
  have hC := mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr (hB.trans hA))
  have he : (j : ℝ) * log (y / x) + (n - j : ℕ) * log ((1 - y) / (1 - x)) ≤
      -(n : ℝ) * (x * log (x / y) + (1 - x) * log ((1 - x) / (1 - y))) := by
    rw [Nat.cast_sub hjn]
    simp only [log_div hx.ne' hy0.ne', log_div hy0.ne' hx.ne',
      log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hy).ne',
      log_div (sub_pos.mpr hy).ne' (sub_pos.mpr hx1).ne'] at hC ⊢
    linarith only [hC]
  calc
    _ = exp (j * log (y / x) + (n - j : ℕ) * log ((1 - y) / (1 - x))) *
        ((n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)) := by
      rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (div_pos hy0 hx),
        exp_log (div_pos (sub_pos.mpr hy) (sub_pos.mpr hx1)), div_pow, div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by positivity)

/-- **Upper tail of an integer-shape Beta posterior.** Let $s,f$ be nonnegative integers and
put $m=s+f+1$. For $0<x<y<1$ and $s\le mx$, the probability that a
$\mathrm{Beta}(s+1,f+1)$ draw is strictly above $y$ is at most $\exp[-m d(x,y)]$,
where $d(x,y)=x\log(x/y)+(1-x)\log((1-x)/(1-y))$ is Bernoulli relative entropy in nats.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
J. ACM 64(5), 2017, doi:10.1145/3088510. In the
[corrected author copy](http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf), see p. A:11,
proof of Lemma 2.12 after (6), and p. A:23, Facts 1 and 3. -/
theorem betaMeasure_nat_real_Ioi_le_exp_binaryRelativeEntropy (s f : ℕ) {x y : unitInterval}
    (hx : 0 < (x : ℝ)) (hxy : (x : ℝ) < y) (hy : (y : ℝ) < 1)
    (hs : (s : ℝ) ≤ ((s + f + 1 : ℕ) : ℝ) * x) :
    (betaMeasure ((s : ℝ) + 1) ((f : ℝ) + 1)).real (Ioi (y : ℝ)) ≤
      exp (-((s + f + 1 : ℕ) : ℝ) * (binaryRelativeEntropy x y).toReal) := by
  let m := s + f + 1
  have hk : s + 1 ≤ m := by dsimp [m]; omega
  let := isProbabilityMeasureBeta (α := (s : ℝ) + 1) (β := (f : ℝ) + 1)
    (by positivity) (by positivity)
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, betaMeasure_nat_real_Iic s f y.2,
    (binaryRelativeEntropy_spec x y).2.2.2.1 hx (hxy.trans hy) (hx.trans hxy) hy, EReal.toReal_coe]
  let D := (x : ℝ) * log ((x : ℝ) / y) + (1 - (x : ℝ)) * log ((1 - (x : ℝ)) / (1 - (y : ℝ)))
  change 1 - binomTail m (s + 1) y ≤ exp (-(m : ℝ) * D)
  rw [lowerMass_eq m (s + 1) (by omega) y]
  calc
    _ ≤ ∑ j ∈ range (s + 1), exp (-(m : ℝ) * D) *
        ((m.choose j : ℝ) * (x : ℝ) ^ j * (1 - (x : ℝ)) ^ (m - j)) := by
      apply sum_le_sum
      intro j hj
      have hjs : j ≤ s := Nat.le_of_lt_succ (mem_range.mp hj)
      exact tiltedMass_le m j (by omega) hx hxy hy ((by exact_mod_cast hjs : (j : ℝ) ≤ s).trans hs)
    _ = exp (-(m : ℝ) * D) * (1 - binomTail m (s + 1) x) := by
      rw [lowerMass_eq m (s + 1) (by omega) x, mul_sum]
    _ ≤ _ := by
      have hn : 0 ≤ binomTail m (s + 1) x := by
        unfold binomTail
        exact sum_nonneg fun j _ ↦ mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg x.2.1 _))
          (pow_nonneg (sub_nonneg.mpr x.2.2) _)
      nlinarith [exp_pos (-(m : ℝ) * D), mul_nonneg (exp_pos (-(m : ℝ) * D)).le hn]

/-- **Horizon threshold for a Beta upper tail.** Suppose an arm has $s$ successes and $f$
failures, with $m=s+f+1$. Let $0<x<y<1$, assume $s\le mx$, and fix a positive horizon $T$.
Once $m d(x,y)\ge\log T$, a $\mathrm{Beta}(s+1,f+1)$ draw exceeds $y$ with probability at
most $1/T$, where $d(x,y)=x\log(x/y)+(1-x)\log((1-x)/(1-y))$ in nats.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
J. ACM 64(5), 2017, doi:10.1145/3088510. In the
[corrected author copy](http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf), see p. A:11,
proof of Lemma 2.12 after (6), and p. A:23, Facts 1 and 3. The source applies the bound to arms
played more than $L(T)=\log T/d(x,y)$ times; the weaker condition $m d(x,y)\ge\log T$ here
comes from its displayed inequality chain. -/
theorem betaMeasure_nat_real_Ioi_le_inv_horizon (s f T : ℕ) (hT : 0 < T) {x y : unitInterval}
    (hx : 0 < (x : ℝ)) (hxy : (x : ℝ) < y) (hy : (y : ℝ) < 1)
    (hs : (s : ℝ) ≤ ((s + f + 1 : ℕ) : ℝ) * x)
    (ht : log T ≤ ((s + f + 1 : ℕ) : ℝ) * (binaryRelativeEntropy x y).toReal) :
    (betaMeasure ((s : ℝ) + 1) ((f : ℝ) + 1)).real (Ioi (y : ℝ)) ≤ (T : ℝ)⁻¹ := by
  refine (betaMeasure_nat_real_Ioi_le_exp_binaryRelativeEntropy s f hx hxy hy hs).trans ?_
  calc
    _ ≤ exp (-(log T)) := exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg ht)
    _ = _ := by rw [exp_neg, exp_log (by exact_mod_cast hT : (0 : ℝ) < T)]

end ProbabilityTheory
