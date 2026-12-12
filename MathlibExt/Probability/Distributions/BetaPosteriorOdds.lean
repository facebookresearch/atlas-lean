/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import MathlibExt.Probability.Statistics.ExactTests.BinomialTest
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Reciprocal Beta posterior success probabilities at fixed sample sizes

For a threshold `y`, `n` trials and `s` successes, `betaPosteriorExceedance n s y` is the mass of
`(y, ∞)` under `Beta(s + 1, n - s + 1)`. It equals a binomial distribution function, it is positive
for `0 < y < 1`, and, at a fixed sample size with binomial success counts, the expected posterior
odds against exceeding `y` and the upward deviations of the smoothed success fraction are
summable over the sample size. No rates or constants are stated.

## Main statements

* `betaPosteriorExceedance_eq_binomial_Iic`: the Beta upper tail as a binomial distribution
  function.
* `summable_integral_betaPosteriorExceedance_inv_sub_one`: summability of the expected
  reciprocal minus one, for `0 < y < μ < 1`.
* `summable_integral_binomial_smoothed_overestimate`: summability of the probabilities that the
  smoothed success fraction exceeds `x`, for `0 < μ < x < 1`.

## References

* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5),
  2017, DOI 10.1145/3088510; corrected author copy
  http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Definitions 2.2 and 2.7 (p. A:7),
  Lemma 2.9 (p. A:9), Lemma 2.11 (p. A:10), Fact 3 (p. A:23) and the proof of Lemma 2.9 in
  Appendix B (pp. A:23–A:27).
-/

@[expose] public section

open MeasureTheory Finset Real Set Filter
open scoped Topology

namespace ProbabilityTheory

/-- **Posterior probability of exceeding a Bernoulli threshold.** For a threshold $y \in [0, 1]$,
a number $n$ of trials and a number $s$ of successes, $p_n(s)$ is the mass of $(y, \infty)$ under
$\mathrm{Beta}(s + 1, (n - s) + 1)$, where the failure count $n - s$ is truncated at $0$: for
$s > n$ it is the mass of $(y, \infty)$ under $\mathrm{Beta}(s + 1, 1)$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Definition 2.7
(p. A:7) (the posterior probability $p_{i,t}$ that the sample of the optimal arm exceeds $y_i$)
and the proof of Lemma 2.9 in Appendix B (pp. A:23–A:27); the source uses only $s \le n$. -/
noncomputable def betaPosteriorExceedance (n s : ℕ) (y : unitInterval) : ℝ :=
  (betaMeasure ((s : ℝ) + 1) (((n - s : ℕ) : ℝ) + 1)).real (Ioi (y : ℝ))

/-- **Beta upper tail as a binomial distribution function.** For $s \le n$ and $y \in [0, 1]$,
the mass $p_n(s)$ of $(y, \infty)$ under $\mathrm{Beta}(s + 1, n - s + 1)$ is the probability
that a binomial variable with parameters $n + 1$ and $y$ is at most $s$:
$p_n(s) = \mathbb{P}(\mathrm{Bin}(n + 1, y) \le s)$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Fact 3
(p. A:23) (the Beta distribution function at positive integer shapes as one minus a binomial
distribution function) and the start of the proof of Lemma 2.9 in Appendix B (p. A:23), which
states this identity: after $n$ trials with $s$ successes, the posterior probability of
exceeding $y$ is $\mathbb{P}(\mathrm{Bin}(n + 1, y) \le s)$. -/
theorem betaPosteriorExceedance_eq_binomial_Iic {n s : ℕ} (hs : s ≤ n) (y : unitInterval) :
    betaPosteriorExceedance n s y = (binomial (n + 1) y).real (Set.Iic s) := by
  let := isProbabilityMeasureBeta (α := (s : ℝ) + 1) (β := ((n - s : ℕ) : ℝ) + 1)
    (by positivity) (by positivity)
  rw [betaPosteriorExceedance, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    betaMeasure_nat_real_Iic _ _ y.2,
    MathlibExt.Probability.Statistics.ExactTests.binomial_real_Iic,
    Nat.add_sub_of_le hs]

private lemma mass_lower {n s : ℕ} (hs : s ≤ n) (y : unitInterval) :
    (1 - (y : ℝ)) * (binomial n y).real {s} ≤ betaPosteriorExceedance n s y := by
  rw [betaPosteriorExceedance_eq_binomial_Iic hs]
  refine le_trans ?_ (measureReal_mono (μ := binomial (n + 1) y)
    (s₁ := ({s} : Set ℕ)) (s₂ := Set.Iic s) (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl)))
  simp only [binomial_real_singleton, show n + 1 - s = (n - s) + 1 by omega, pow_succ]
  have hc : (n.choose s : ℝ) ≤ (n + 1).choose s := by exact_mod_cast Nat.choose_le_succ n s
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (pow_nonneg y.2.1 s)) (mul_nonneg (pow_nonneg (sub_nonneg.mpr y.2.2) (n - s))
      (sub_nonneg.mpr y.2.2))
  linarith only [hm]

/-- **Positivity of the exceedance probability.** For $s \le n$ and $0 < y < 1$, the mass $p_n(s)$
of $(y, \infty)$ under $\mathrm{Beta}(s + 1, n - s + 1)$ is positive: $p_n(s) > 0$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Definition 2.7
(p. A:7) and the proof of Lemma 2.9 in Appendix B (pp. A:23–A:27) (which divide by this
probability); the source does not state positivity as a result. -/
theorem betaPosteriorExceedance_pos {n s : ℕ} (hs : s ≤ n) {y : unitInterval}
    (hy : 0 < (y : ℝ)) (hy' : (y : ℝ) < 1) : 0 < betaPosteriorExceedance n s y := by
  refine lt_of_lt_of_le (mul_pos (sub_pos.mpr hy') ?_) (mass_lower hs y)
  rw [binomial_real_singleton]
  have hc : 0 < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  exact mul_pos (mul_pos hc (pow_pos hy _)) (pow_pos (sub_pos.mpr hy') _)

private noncomputable def ell (p q z : ℝ) : ℝ :=
  z * log (p / q) + (1 - z) * log ((1 - p) / (1 - q))

private lemma ell_neg {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hne : p ≠ q) : ell p q q < 0 := by
  have h₁ := mul_lt_mul_of_pos_left
    (log_lt_sub_one_of_pos (div_pos hp hq) (by simpa [div_eq_one_iff_eq hq.ne'] using hne)) hq
  have h₂ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp') (sub_pos.mpr hq'))) (sub_nonneg.mpr hq'.le)
  have h₃ : q * (p / q - 1) = p - q := by field_simp
  have h₄ : (1 - q) * ((1 - p) / (1 - q) - 1) = q - p := by field_simp; ring
  unfold ell
  linarith only [h₁, h₂, h₃, h₄]

private lemma mass_tilt {n s : ℕ} (hs : s ≤ n) {p q : unitInterval} {z : ℝ}
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1)
    (hc : ((s : ℝ) - n * z) *
      (log ((p : ℝ) / q) - log ((1 - (p : ℝ)) / (1 - (q : ℝ)))) ≤ 0) :
    (binomial n p).real {s} ≤ exp (n * ell p q z) * (binomial n q).real {s} := by
  let A := log ((p : ℝ) / q)
  let B := log ((1 - (p : ℝ)) / (1 - (q : ℝ)))
  have he : s * A + (n - s : ℕ) * B ≤ n * ell p q z := by
    rw [Nat.cast_sub hs]
    unfold A B ell
    linarith only [hc]
  calc
    _ = exp (s * A + (n - s : ℕ) * B) * (binomial n q).real {s} := by
      rw [binomial_real_singleton, binomial_real_singleton, exp_add, exp_nat_mul, exp_nat_mul,
        show exp A = (p : ℝ) / q from exp_log (div_pos hp hq),
        show exp B = (1 - (p : ℝ)) / (1 - (q : ℝ)) from
          exp_log (div_pos (sub_pos.mpr hp') (sub_pos.mpr hq')), div_pow, div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) measureReal_nonneg

private lemma slope_nonneg {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1) :
    0 ≤ log (p / q) - log ((1 - p) / (1 - q)) := by
  have h₁ := log_nonneg ((one_le_div hq).2 hqp)
  have h₂ := log_nonpos (div_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr (hqp.trans hp.le)))
    ((div_le_one (sub_pos.mpr (hqp.trans_lt hp))).2 (by linarith : 1 - p ≤ 1 - q))
  linarith

private theorem upper_tail_tilt (m k : ℕ) {y z : unitInterval} (hy : 0 < (y : ℝ))
    (hyz : (y : ℝ) < z) (hz : (z : ℝ) < 1) (hk : m * (z : ℝ) ≤ k) :
    binomTail m k y ≤ exp (m * ell y z z) := by
  have ha := log_nonpos (div_nonneg hy.le (hy.trans hyz).le)
    ((div_le_one (hy.trans hyz)).2 hyz.le)
  have hb := log_nonneg ((one_le_div (sub_pos.mpr hz)).2 (by linarith : 1 - (z : ℝ) ≤ 1 - y))
  calc
    _ = ∑ s ∈ Finset.Icc k m, (binomial m y).real {s} := by
      simp [binomTail, binomial_real_singleton]
    _ ≤ ∑ s ∈ Finset.Icc k m, exp (m * ell y z z) * (binomial m z).real {s} := by
      refine sum_le_sum fun s hs ↦ mass_tilt (mem_Icc.mp hs).2 hy (hyz.trans hz)
        (hy.trans hyz) hz (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ?_) (by linarith))
      exact hk.trans (by exact_mod_cast (mem_Icc.mp hs).1)
    _ ≤ _ := by
      rw [← mul_sum, sum_measureReal_singleton]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (measureReal_le_one (μ := binomial m z) (s := (Finset.Icc k m : Set ℕ))) (exp_pos _).le

private lemma cutoff {μ y : unitInterval} (hy : 0 < (y : ℝ)) (hyμ : (y : ℝ) < μ)
    (hμ : (μ : ℝ) < 1) : ∃ z : unitInterval, (y : ℝ) < z ∧ (z : ℝ) < μ ∧ ell μ y z < 0 := by
  have h₀ := ell_neg (hy.trans hyμ) hμ hy (hyμ.trans hμ) hyμ.ne'
  have hcont : Continuous fun z : ℝ ↦ ell μ y z := by unfold ell; fun_prop
  have he : ∀ᶠ z in 𝓝[>] (y : ℝ), (y : ℝ) < z ∧ z < μ ∧ ell μ y z < 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hyμ),
      mem_nhdsWithin_of_mem_nhds (hcont.continuousAt (Iio_mem_nhds h₀))] with z hz h₁ h₂
    exact ⟨hz, h₁, h₂⟩
  obtain ⟨z, hz, hz', h⟩ := he.exists
  exact ⟨⟨z, (hy.trans hz).le, (hz'.trans hμ).le⟩, hz, hz', h⟩

private lemma summable_linear_exp {v : ℝ} (hv : v < 0) (c : ℝ) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) * (c * exp (n * v)) := by
  have h₀ := summable_pow_mul_exp_neg_nat_mul 0 (neg_pos.mpr hv)
  have h₁ := summable_pow_mul_exp_neg_nat_mul 1 (neg_pos.mpr hv)
  apply ((h₁.add h₀).mul_left c).congr
  intro n
  simp only [neg_neg, pow_one, pow_zero, one_mul]
  rw [mul_comm v]
  ring

/-- **Summable posterior odds below a fixed threshold.** Fix $0 < y < \mu < 1$. For each sample
size $n \ge 0$, let $S_n$ have the binomial law with parameters $n$ and $\mu$, and let $p_n(s)$ be
the mass of $(y, \infty)$ under $\mathrm{Beta}(s + 1, n - s + 1)$. Then the series of
expectations

$$\sum_{n \ge 0} \mathbb{E}\big[1 / p_n(S_n) - 1\big]$$

converges. The expectation is at the fixed sample size $n$, not conditional on a data-dependent
number of pulls being $n$, and the statement gives no rate and no bound on the sum.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Lemma 2.9
(p. A:9) and its proof in Appendix B (pp. A:23–A:27) (explicit gap-dependent bounds on each
expectation, written as the sum over $s$ at a fixed number of plays), and inequality (4) and
Lemma 2.10 (p. A:9) (the sum of these bounds up to the horizon, bounded independently of the
horizon); here only the convergence is stated, with no constants. -/
theorem summable_integral_betaPosteriorExceedance_inv_sub_one {μ y : unitInterval}
    (hy : 0 < (y : ℝ)) (hyμ : (y : ℝ) < μ) (hμ : (μ : ℝ) < 1) :
    Summable fun n : ℕ ↦ ∫ s, (betaPosteriorExceedance n s y)⁻¹ - 1 ∂binomial n μ := by
  obtain ⟨z, hyz, hzμ, hv⟩ := cutoff hy hyμ hμ
  let v := ell μ y z
  let u := ell y z z
  have hu : u < 0 := ell_neg hy (hyμ.trans hμ) (hy.trans hyz) (hzμ.trans hμ) hyz.ne
  have hy1 : 0 < 1 - (y : ℝ) := sub_pos.mpr (hyμ.trans hμ)
  have huz : 0 < 1 - exp u := sub_pos.mpr (exp_lt_one_iff.mpr hu)
  have hrepr (n : ℕ) : (∫ s, (betaPosteriorExceedance n s y)⁻¹ - 1 ∂binomial n μ) =
      ∑ s ∈ range (n + 1), (binomial n μ).real {s} * ((betaPosteriorExceedance n s y)⁻¹ - 1) := by
    simp only [integral_binomial, binomial_real_singleton, smul_eq_mul, Nat.range_succ_eq_Iic]
  have hw (n s : ℕ) (hs : s ≤ n) : 0 < betaPosteriorExceedance n s y :=
    betaPosteriorExceedance_pos hs hy (hyμ.trans hμ)
  have hw1 (n s : ℕ) (hs : s ≤ n) : betaPosteriorExceedance n s y ≤ 1 := by
    rw [betaPosteriorExceedance_eq_binomial_Iic hs]
    exact measureReal_le_one
  let C := (1 - (y : ℝ))⁻¹
  let D := (1 - exp u)⁻¹
  have oneTerm (n s : ℕ) (hs : s ≤ n) :
      (binomial n μ).real {s} * ((betaPosteriorExceedance n s y)⁻¹ - 1) ≤
        C * exp (n * v) + D * exp (n * u) := by
    let W := betaPosteriorExceedance n s y
    have hW : 0 < W := hw n s hs
    have hW1 : W ≤ 1 := hw1 n s hs
    have hM : (binomial n μ).real {s} ≤ 1 := measureReal_le_one
    have hD : 0 ≤ D * exp (n * u) := mul_nonneg (inv_nonneg.mpr huz.le) (exp_pos _).le
    have hC : 0 ≤ C * exp (n * v) := mul_nonneg (inv_nonneg.mpr hy1.le) (exp_pos _).le
    change (binomial n μ).real {s} * (W⁻¹ - 1) ≤ _
    by_cases hlow : (s : ℝ) ≤ n * (z : ℝ)
    · apply le_add_of_le_of_nonneg ?_ hD
      have ht := mass_tilt hs (hy.trans hyμ) hμ hy (hyμ.trans hμ)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlow) (slope_nonneg hy hyμ.le hμ))
      have hL : (1 - (y : ℝ)) * (binomial n y).real {s} ≤ W := mass_lower hs y
      have h' : (binomial n μ).real {s} / W ≤ exp (n * v) / (1 - (y : ℝ)) := by
        apply (div_le_div_iff₀ hW hy1).2
        nlinarith only [mul_le_mul_of_nonneg_left hL (exp_pos (n * v)).le,
          mul_le_mul_of_nonneg_right ht hy1.le]
      calc _ ≤ (binomial n μ).real {s} / W := by
             rw [div_eq_mul_inv]; gcongr; linarith
           _ ≤ _ := by simpa only [C, div_eq_mul_inv, mul_comm] using h'
    · apply le_add_of_nonneg_of_le hC
      have hsig : (n + 1 : ℕ) * (z : ℝ) ≤ (s + 1 : ℕ) := by
        push_cast; nlinarith [lt_of_not_ge hlow, z.2.2]
      have hbad : 1 - W ≤ exp (((n + 1 : ℕ) : ℝ) * u) := by
        have he := betaPosteriorExceedance_eq_binomial_Iic hs y
        rw [MathlibExt.Probability.Statistics.ExactTests.binomial_real_Iic] at he
        change 1 - betaPosteriorExceedance n s y ≤ _
        rw [he, sub_sub_cancel]
        exact upper_tail_tilt _ _ hy hyz (hzμ.trans hμ) hsig
      have hsmall : 1 - W ≤ exp u := hbad.trans (exp_le_exp.mpr (by
        push_cast; nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu.le]))
      have hnum : 1 - W ≤ exp (n * u) := hbad.trans (exp_le_exp.mpr (by push_cast; linarith))
      have hden : 1 - exp u ≤ W := by linarith
      have hr : (1 - W) / W ≤ exp (n * u) / (1 - exp u) := by
        apply (div_le_div_iff₀ hW huz).2
        exact (mul_le_mul_of_nonneg_right hnum huz.le).trans
          (mul_le_mul_of_nonneg_left hden (exp_pos _).le)
      calc _ = (binomial n μ).real {s} * ((1 - W) / W) := by congr 1; field_simp
           _ ≤ (1 - W) / W := mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hW1) hW.le) hM
           _ ≤ _ := by simpa only [D, div_eq_mul_inv, mul_comm] using hr
  apply Summable.of_nonneg_of_le (f := fun n : ℕ ↦
    (n + 1 : ℝ) * (C * exp (n * v)) + (n + 1 : ℝ) * (D * exp (n * u)))
  · intro n
    rw [hrepr]
    apply sum_nonneg
    intro s hs
    have hsn := Nat.le_of_lt_succ (mem_range.mp hs)
    exact mul_nonneg measureReal_nonneg (sub_nonneg.mpr
      ((one_le_inv₀ (hw n s hsn)).2 (hw1 n s hsn)))
  · intro n
    rw [hrepr, ← mul_add]
    calc _ ≤ ∑ _s ∈ range (n + 1), (C * exp (n * v) + D * exp (n * u)) :=
            sum_le_sum fun s hs ↦ oneTerm n s (Nat.le_of_lt_succ (mem_range.mp hs))
         _ = _ := by simp [nsmul_eq_mul, mul_add]
  · exact (summable_linear_exp hv C).add (summable_linear_exp hu D)

/-- **Summable upward deviations of the Bernoulli success fraction.** Fix $0 < \mu < x < 1$.
For each sample size $n \ge 0$, let $S_n$ have the binomial law with parameters $n$ and $\mu$.
Then the series

$$\sum_{n \ge 0} \mathbb{P}\big(S_n / (n + 1) > x\big)$$

converges; the statement gives no rate and no bound on the sum.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Definition 2.2
(p. A:7) (the smoothed empirical mean $S_i(t) / (k_i(t) + 1)$) and the proof of Lemma 2.11
(p. A:10), which bounds every partial sum of this series (indexed there by the plays of a
suboptimal arm) by an explicit constant; no constant is given here. -/
theorem summable_integral_binomial_smoothed_overestimate {μ x : unitInterval}
    (hμ : 0 < (μ : ℝ)) (hμx : (μ : ℝ) < x) (hx : (x : ℝ) < 1) :
    Summable fun n : ℕ ↦ ∫ s, (if (n + 1 : ℝ) * x < (s : ℝ) then (1 : ℝ) else 0)
      ∂binomial n μ := by
  let v := ell μ x x
  have hv : v < 0 := ell_neg hμ (hμx.trans hx) (hμ.trans hμx) hx hμx.ne
  have hn (n : ℕ) : 0 ≤ ∫ s, (if (n + 1 : ℝ) * x < (s : ℝ) then (1 : ℝ) else 0)
      ∂binomial n μ := integral_nonneg fun _ ↦ by split <;> norm_num
  refine Summable.of_nonneg_of_le hn (f := fun n : ℕ ↦ exp (n * v)) ?_
    (Real.summable_exp_nat_mul_iff.mpr hv)
  intro n
  let a := ⌊(n + 1 : ℝ) * x⌋₊ + 1
  have ha (s : ℕ) : (n + 1 : ℝ) * x < (s : ℝ) ↔ a ≤ s := by
    change _ ↔ ⌊_⌋₊ < s
    exact (Nat.floor_lt (mul_nonneg (by positivity : 0 ≤ (n + 1 : ℝ)) x.2.1)).symm
  have he : (fun s : ℕ ↦ if (n + 1 : ℝ) * x < (s : ℝ) then (1 : ℝ) else 0) =
      (Set.Ici a).indicator (fun _ ↦ (1 : ℝ)) := by
    ext s
    simp only [Set.indicator_apply, Set.mem_Ici, ha]
  rw [he, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  change MathlibExt.Probability.Statistics.ExactTests.upperTail (binomial n μ) a ≤ _
  rw [MathlibExt.Probability.Statistics.ExactTests.upperTail_binomial]
  apply upper_tail_tilt _ _ hμ hμx hx
  have hf := Nat.lt_floor_add_one ((n + 1 : ℝ) * x)
  change (n : ℝ) * x ≤ ((⌊(n + 1 : ℝ) * x⌋₊ + 1 : ℕ) : ℝ)
  push_cast
  linarith [x.2.1]

end ProbabilityTheory
