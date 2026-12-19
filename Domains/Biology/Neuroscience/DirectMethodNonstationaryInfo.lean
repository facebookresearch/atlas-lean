/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import MathlibExt.Probability.LearningTheory.EmpiricalDistribution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct-method information for a fixed stimulus

Trials are independent draws of an entire response vector from the law conditional on the
presented stimulus. No independence or stationarity is imposed across time within that vector.
All logarithms are natural. The finite time average is taken before sending the trial count to
infinity; the alphabet of spike words may itself be infinite. For nonempty times and probability
rows, `Finset.univ.expect` applied word by word gives the pooled response law. With no times,
the expectation instead gives zero mass everywhere, not a probability law.
-/

@[expose] public section

namespace Neuroscience.DirectMethod

open Filter MeasureTheory Real Finset
open scoped Topology

open scoped Classical in
/-- **Word frequency at one time.**
Let `x` be a sequence of trials on any word alphabet, `t` an observation time, and `r` a word.
For a positive trial count `m`, the mass is `(1/m) ∑_{k < m} 1{xₖ(t) = r}`.
The paper defines the frequency only for positive sample sizes. At zero trials, `empFreq`
gives zero mass to every word by convention, not a probability law.
Sources: V. Q. Vu, B. Yu and R. E. Kass, *Information In The Non-Stationary Case*,
arXiv:0806.3978v2, §2, eq. (2). -/
noncomputable def wordFrequency {T W : Type*} (x : ℕ → T → W) (m : ℕ) (t : T) (r : W) : ℝ :=
  empFreq (fun k : Fin m => x k t) r

open scoped Classical in
/-- **Frequency as an average of indicators.**
Let `x` be any sequence of trials, `t` a time, and `r` a word.
For a positive sample size `m`, the empirical frequency is `(1/m) ∑_{k < m} 1{xₖ(t) = r}`.
At `m = 0` both expressions are zero by convention, extending the paper's formula.
Sources: V. Q. Vu, B. Yu and R. E. Kass, *Information In The Non-Stationary Case*,
arXiv:0806.3978v2, §2, eq. (2) (positive sample size). -/
theorem wordFrequency_eq_indicator_sum {T W : Type*} (x : ℕ → T → W) (m : ℕ) (t : T) (r : W) :
    wordFrequency x m t r = (m : ℝ)⁻¹ * ∑ k ∈ range m, if x k t = r then 1 else 0 := by
  rw [wordFrequency, empFreq, natCast_card_filter, div_eq_inv_mul, ← Fin.sum_univ_eq_sum_range]

/-- **Word entropy in nats.**
Let `p` assign a real mass to each word. Sum `−p(r) log p(r)` over the words, using zero at
zero mass.
For a probability law of finite entropy this is Shannon entropy in nats.
For a nonsummable family the real series operation returns zero.
Sources: V. Q. Vu, B. Yu and R. E. Kass, *Information In The Non-Stationary Case*,
arXiv:0806.3978v2, §2, eqs. (3)–(4), and §3.1. -/
noncomputable def wordEntropy {W : Type*} (p : W → ℝ) : ℝ := ∑' r, negMulLog (p r)

/-- **Divergence to the pooled word law.**
Let `T` be finite and let `p` assign real word masses at each time.
For `t ∈ T`, sum `pₜ(r) log (pₜ(r) / meanᵤ pᵤ(r))` over words; a zero numerator contributes zero.
For probability rows on nonempty `T`, the denominator is positive wherever the numerator is
positive. Real division by zero, log at zero, and nonsummable real sums return zero.
Sources: V. Q. Vu, B. Yu and R. E. Kass, *Information In The Non-Stationary Case*,
arXiv:0806.3978v2, §3, eq. (9), and §3.1. -/
noncomputable def divergenceToPool {T W : Type*} [Fintype T] (p : T → W → ℝ) (t : T) : ℝ :=
  ∑' r, p t r * log (p t r / univ.expect fun u => p u r)

/-- **Direct-method information.**
Let `T` be finite and let `p` assign real word masses at each time. Subtract the mean of the
individual entropies from the entropy of the time-averaged masses.
For nonempty times and finite-entropy probability rows the units are nats. With no times, the
mean has zero total mass, not one. Nonsummable real entropy series return zero.
Sources: V. Q. Vu, B. Yu and R. E. Kass, *Information In The Non-Stationary Case*,
arXiv:0806.3978v2, §2, eq. (5). -/
noncomputable def directInformation {T W : Type*} [Fintype T] (p : T → W → ℝ) : ℝ :=
  wordEntropy (fun r => univ.expect fun t => p t r) - univ.expect fun t => wordEntropy (p t)

private theorem weighted_frequency {T W : Type*} (x : ℕ → T → W) (m : ℕ) (t : T) (w : W → ℝ) :
    HasSum (fun r => wordFrequency x m t r * w r)
      ((m : ℝ)⁻¹ * ∑ k ∈ range m, w (x k t)) := by
  classical
  have h (k : ℕ) : HasSum (fun r => (if x k t = r then (1 : ℝ) else 0) * w r) (w (x k t)) := by
    convert! (hasSum_ite_eq' (x k t) (w (x k t))) using 1
    ext r
    split_ifs with he <;> simp_all
  simpa only [wordFrequency_eq_indicator_sum, mul_assoc, sum_mul] using
    (hasSum_sum (s := range m) fun k _ => h k).mul_left (m : ℝ)⁻¹

private theorem frequency_mem {T W : Type*} (x : ℕ → T → W) (m : ℕ) (t : T) (r : W) :
    wordFrequency x m t r ∈ Set.Icc 0 1 := by
  constructor
  · rw [wordFrequency_eq_indicator_sum]
    positivity
  · rcases m.eq_zero_or_pos with rfl | hm
    · simp [wordFrequency_eq_indicator_sum]
    · have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
      rw [wordFrequency_eq_indicator_sum, inv_mul_le_iff₀ hm', mul_one]
      calc
        _ ≤ ∑ _k ∈ range m, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
        _ = _ := by simp

private theorem mean_tendsto {T : Type*} [Fintype T] {a : ℕ → T → ℝ} {b : T → ℝ}
    (h : ∀ t, Tendsto (fun m => a m t) atTop (𝓝 (b t))) :
    Tendsto (fun m => univ.expect (a m)) atTop (𝓝 (univ.expect b)) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact tendsto_const_nhds.mul (tendsto_finsetSum univ fun t _ => h t)

private theorem mean_hasSum {T W : Type*} [Fintype T] {f : T → W → ℝ} {a : T → ℝ}
    (h : ∀ t, HasSum (f t) (a t)) :
    HasSum (fun r => univ.expect fun t => f t r) (univ.expect a) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (hasSum_sum (s := univ) fun t _ => h t).mul_left _

private theorem pool_bounds {T : Type*} [Fintype T] [Nonempty T] (p : T → ℝ)
    (hp : ∀ t, p t ∈ Set.Icc 0 1) (t : T) :
    univ.expect p ∈ Set.Icc 0 1 ∧ p t ≤ (Fintype.card T : ℝ) * univ.expect p := by
  have hn : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : 0 ≤ ∑ u, p u := sum_nonneg fun u _ => (hp u).1
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  refine ⟨⟨mul_nonneg (inv_nonneg.mpr hn.le) hs, ?_⟩,
    single_le_sum (f := p) (fun u _ => (hp u).1) (mem_univ t)⟩
  rw [inv_mul_le_iff₀ hn, mul_one]
  simpa using sum_le_sum (s := (univ : Finset T)) (g := fun _ => (1 : ℝ)) fun u _ => (hp u).2

private noncomputable def crossTerm (x y : ℝ) := x * (-log y)

private theorem cross_bounds {x y n : ℝ} (hx : 0 ≤ x) (hy : y ∈ Set.Icc 0 1)
    (hn : 0 < n) (hxy : x ≤ n * y) :
    0 ≤ crossTerm x y ∧ crossTerm x y ≤ negMulLog x + x * log n := by
  refine ⟨mul_nonneg hx (neg_nonneg.mpr (log_nonpos hy.1 hy.2)), ?_⟩
  rcases hx.eq_or_lt with h | hx'
  · simp [← h, crossTerm]
  have hy' : 0 < y := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hn.le h]
  have hlog := log_le_log hx' hxy
  rw [log_mul hn.ne' hy'.ne'] at hlog
  unfold crossTerm negMulLog
  nlinarith [mul_le_mul_of_nonneg_left hlog hx]

private theorem kl_term {x y n : ℝ} (hx : 0 ≤ x) (hxy : x ≤ n * y) :
    x * log (x / y) = crossTerm x y - negMulLog x := by
  by_cases h : x = 0
  · simp [h, crossTerm]
  have h' : y ≠ 0 := by
    rintro rfl
    exact h (le_antisymm (by simpa only [mul_zero] using hxy) hx)
  rw [log_div h h']
  simp only [crossTerm, negMulLog]
  ring

private theorem pool_algebra {T W : Type*} [Fintype T] [Nonempty T] {p : T → W → ℝ}
    (hp : ∀ t r, p t r ∈ Set.Icc 0 1) (hs : ∀ t, Summable fun r => negMulLog (p t r))
    (hc : ∀ t, Summable fun r => crossTerm (p t r) (univ.expect fun u => p u r)) :
    let C := fun t => ∑' r, crossTerm (p t r) (univ.expect fun u => p u r)
    wordEntropy (fun r => univ.expect fun t => p t r) = univ.expect C ∧
    ∀ t, divergenceToPool p t = C t - wordEntropy (p t) := by
  constructor
  · have h := (mean_hasSum fun t => (hc t).hasSum).tsum_eq
    convert! h using 1
    apply tsum_congr
    intro r
    simp [crossTerm, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, negMulLog, ← sum_mul,
      mul_assoc]
  · intro t
    unfold divergenceToPool wordEntropy
    rw [← (hc t).tsum_sub (hs t)]
    apply tsum_congr
    intro r
    exact kl_term (hp t r).1 (pool_bounds (fun u => p u r) (fun u => hp u r) t).2

private theorem information_identity {T W : Type*} [Fintype T] [Nonempty T] {p : T → W → ℝ}
    (hp : ∀ t r, p t r ∈ Set.Icc 0 1) (hs : ∀ t, Summable fun r => negMulLog (p t r))
    (hc : ∀ t, Summable fun r => crossTerm (p t r) (univ.expect fun u => p u r)) :
    directInformation p = univ.expect (divergenceToPool p) := by
  obtain ⟨hpool, hdiv⟩ := pool_algebra hp hs hc
  rw [directInformation, hpool]
  simp only [hdiv, expect_sub_distrib]

/-- **Empirical divergence identity.**
Let the observation times form a finite nonempty set.
Let `x` be any sequence of response trials on any alphabet and `m` any sample size.
The pooled entropy minus mean noise entropy equals the average divergence of the empirical
time-specific laws to their pool. The paper states the identity for positive sample sizes.
At zero trials both sides are zero by the empty-sample convention used here. No independence
or stationarity assumption is needed.
Sources: V. Q. Vu, B. Yu and R. E. Kass, *Information In The Non-Stationary Case*,
arXiv:0806.3978v2, §3, Proposition 1 and eqs. (6)–(12). -/
theorem empirical_information_eq_mean_divergence {T W : Type*} [Fintype T] [Nonempty T]
    (x : ℕ → T → W) (m : ℕ) :
    directInformation (wordFrequency x m) = univ.expect (divergenceToPool (wordFrequency x m)) := by
  apply information_identity (frequency_mem x m)
  · intro t
    simpa only [negMulLog, neg_mul, mul_neg] using
      (weighted_frequency x m t (fun r => -log (wordFrequency x m t r))).summable
  · intro t
    exact (weighted_frequency x m t _).summable

/-! A moving majorant suffices on the countable alphabet: finite partial sums give the lower
bound, and applying the same bound to the unused part of the majorant gives the upper bound. -/

private theorem eventually_lt_sum {W : Type*} {f : ℕ → W → ℝ} {a : W → ℝ}
    (ha : Summable a) (hf : ∀ m, Summable (f m)) (hpos : ∀ m r, 0 ≤ f m r)
    (h : ∀ r, Tendsto (fun m => f m r) atTop (𝓝 (a r))) {b : ℝ} (hb : b < ∑' r, a r) :
    ∀ᶠ m in atTop, b < ∑' r, f m r := by
  have hs : Tendsto (fun s : Finset W => ∑ r ∈ s, a r) atTop (𝓝 (∑' r, a r)) := ha.hasSum
  obtain ⟨s, hs⟩ := ((tendsto_order.1 hs).1 b hb).exists
  filter_upwards [(tendsto_order.1 (tendsto_finsetSum s fun r _ => h r)).1 b hs] with m hm
  exact hm.trans_le ((hf m).sum_le_tsum s fun r _ => hpos m r)

private theorem moving_majorant {W : Type*} {f g : ℕ → W → ℝ} {a b : W → ℝ}
    (hpos : ∀ m r, 0 ≤ f m r) (hle : ∀ m r, f m r ≤ g m r)
    (hf : ∀ r, Tendsto (fun m => f m r) atTop (𝓝 (a r)))
    (hg : ∀ r, Tendsto (fun m => g m r) atTop (𝓝 (b r)))
    (hgs : ∀ m, Summable (g m)) (hb : Summable b)
    (ht : Tendsto (fun m => ∑' r, g m r) atTop (𝓝 (∑' r, b r))) :
    Tendsto (fun m => ∑' r, f m r) atTop (𝓝 (∑' r, a r)) := by
  have hfs m := Summable.of_nonneg_of_le (hpos m) (hle m) (hgs m)
  have ha : Summable a := Summable.of_nonneg_of_le
    (fun r => ge_of_tendsto' (hf r) (fun m => hpos m r))
    (fun r => le_of_tendsto_of_tendsto' (hf r) (hg r) (fun m => hle m r)) hb
  refine tendsto_order.2 ⟨fun _ => eventually_lt_sum ha hfs hpos hf, fun c hc => ?_⟩
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  have hlow := eventually_lt_sum (hb.sub ha) (fun m => (hgs m).sub (hfs m))
    (fun m r => sub_nonneg.mpr (hle m r)) (fun r => (hg r).sub (hf r))
    (b := (∑' r, b r) - d) (by rw [hb.tsum_sub ha]; linarith)
  filter_upwards [hlow, (tendsto_order.1 ht).2 ((∑' r, b r) + (c - d)) (by linarith)]
    with m hm hm'
  rw [(hgs m).tsum_sub (hfs m)] at hm
  linarith

private theorem entropy_majorant {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hz : p = 0 → x = 0) :
    negMulLog x ≤ crossTerm x p + p := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he, hz he.symm, crossTerm]
  have h := negMulLog_le_one_sub_self (div_nonneg hx hp.le : 0 ≤ x / p)
  have he : p * (x / p) = x := by field_simp
  have hid := negMulLog_mul p (x / p)
  rw [he] at hid
  have hxlog : x / p * negMulLog p = crossTerm x p := by
    unfold negMulLog crossTerm
    field_simp
  rw [hxlog] at hid
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

private theorem weighted_slln {T W : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] [Countable W]
    (μ : Measure (T → W)) [IsProbabilityMeasure μ] (t : T) (w : W → ℝ)
    (hw : Summable fun r => (μ.map (Function.eval t)).real {r} * ‖w r‖) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun m => ∑' r, wordFrequency x m t r * w r) atTop
        (𝓝 (∑' r, (μ.map (Function.eval t)).real {r} * w r)) := by
  let ν := μ.map (Function.eval t)
  have hev : Measurable (Function.eval t : (T → W) → W) := measurable_pi_apply t
  have hi : Integrable w ν := by
    simpa only [id_eq, Measure.sum_smul_dirac] using
      (integrable_sum_dirac (x := id) (c := fun r => ν {r}) (f := w)
        (fun _ => measure_ne_top _ _) hw)
  have h := MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers.tendsto_average_coordinates_ae μ
    (hi.comp_measurable hev)
  have he := integral_map hev.aemeasurable hi.aestronglyMeasurable
  filter_upwards [h] with x hx
  simpa only [(weighted_frequency ..).tsum_eq, ← he, integral_countable hi, smul_eq_mul,
    Function.comp_apply, Function.eval_apply, ν] using hx

private theorem null_words {T W : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] [Countable W]
    (μ : Measure (T → W)) [IsProbabilityMeasure μ] (t : T) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ r, (μ.map (Function.eval t)).real {r} = 0 →
      ∀ m, wordFrequency x m t r = 0 := by
  refine ae_all_iff.2 fun r => ?_
  by_cases hz : (μ.map (Function.eval t)).real {r} = 0
  · have hzero := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hz
    rw [Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton r)] at hzero
    have hne : ∀ᵐ z ∂μ, z t ≠ r := by
      simpa only [ae_iff, not_not, Set.preimage, Set.mem_singleton_iff] using hzero
    have hall : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ k, x k t ≠ r :=
      ae_all_iff.2 fun k =>
        (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).quasiMeasurePreserving.ae hne
    filter_upwards [hall] with x hx
    simp [wordFrequency_eq_indicator_sum, hx]
  · exact ae_of_all _ fun _ h => (hz h).elim

private theorem row_limits {T W : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] [Countable W]
    (μ : Measure (T → W)) [IsProbabilityMeasure μ] (t : T)
    (hH : Summable fun r => negMulLog ((μ.map (Function.eval t)).real {r})) :
    let p := fun r => (μ.map (Function.eval t)).real {r}
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ),
      (∀ r, Tendsto (fun m => wordFrequency x m t r) atTop (𝓝 (p r))) ∧
      Tendsto (fun m => wordEntropy (wordFrequency x m t)) atTop (𝓝 (wordEntropy p)) ∧
      (∀ r, p r = 0 → ∀ m, wordFrequency x m t r = 0) := by
  classical
  let ν := μ.map (Function.eval t)
  let p := fun r => ν.real {r}
  have hp (r : W) : p r ∈ Set.Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg, by simp [p, ν]⟩
  have hsum : Summable p := ENNReal.summable_toReal ν.toPMF.tsum_coe_ne_top
  have hc : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ),
      ∀ r, Tendsto (fun m => wordFrequency x m t r) atTop (𝓝 (p r)) := by
    refine ae_all_iff.2 fun r => ?_
    have h := weighted_slln μ t (fun s => if s = r then (1 : ℝ) else 0) (by
      apply (hasSum_ite_eq r (p r)).summable.congr
      intro s
      by_cases he : s = r <;> simp [he, p, ν])
    simpa [mul_ite, p, ν] using h
  have hsur := weighted_slln μ t (fun r => -log (p r)) (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr (log_nonpos (hp _).1 (hp _).2)),
      mul_neg, negMulLog, neg_mul, p, ν] using hH)
  filter_upwards [hc, hsur, null_words μ t] with x hfreq hav hnull
  refine ⟨hfreq, ?_, hnull⟩
  let e := fun m r => wordFrequency x m t r
  let w := fun r => -log (p r)
  have hs m : Summable (fun r => e m r * w r) := (weighted_frequency x m t w).summable
  have hlim : Summable (fun r => p r * w r) := by simpa [negMulLog, w, p, ν] using hH
  apply moving_majorant (g := fun m r => e m r * w r + p r) (b := fun r => p r * w r + p r)
  · exact fun m r => negMulLog_nonneg (frequency_mem x m t r).1 (frequency_mem x m t r).2
  · exact fun m r => entropy_majorant (frequency_mem x m t r).1 (hp r).1 (fun hr => hnull r hr m)
  · exact fun r => continuous_negMulLog.continuousAt.tendsto.comp (hfreq r)
  · exact fun r => ((hfreq r).mul_const _).add_const _
  · exact fun m => (hs m).add hsum
  · exact hlim.add hsum
  · have hadd m := (hs m).tsum_add hsum
    simpa only [hadd, hlim.tsum_add hsum] using hav.add_const (∑' r, p r)

private theorem uniform_of_finite {T : Type*} [Finite T] {f : ℕ → T → ℝ} {g : T → ℝ}
    (h : ∀ t, Tendsto (fun m => f m t) atTop (𝓝 (g t))) : TendstoUniformly f g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  exact eventually_all.2 fun t => (Metric.tendsto_nhds.1 (h t) ε hε).mono fun _ h' => by
    simpa [dist_comm] using h'

/-- **Limit of the direct-method information estimate under non-stationarity.**
Fix the presented stimulus.
Let the observation times form a finite nonempty set.
Let the word alphabet be countable with measurable singletons.
Let `μ` be the conditional probability law of a whole trial's response vector.
Assume the repeated trials are independent and identically distributed under this conditional
law, so the law of the sequence of trials is `μ^ℕ`.
Assume every time marginal `pₜ` has finite entropy.
Almost surely the empirical information converges to the pooled entropy minus mean noise
entropy, equal to the mean divergence to the pool. Pooled entropy also converges, and both
local noise entropy and local divergence converge uniformly over the observation times.
Sources: V. Q. Vu, B. Yu and R. E. Kass, *Information In The Non-Stationary Case*,
arXiv:0806.3978v2, §3.1, Theorem 1, and Appendix A.2. -/
theorem direct_information_limit {T W : Type*} [Fintype T] [Nonempty T] [MeasurableSpace W]
    [MeasurableSingletonClass W] [Countable W] (μ : Measure (T → W)) [IsProbabilityMeasure μ]
    (hH : ∀ t, Summable fun r => negMulLog ((μ.map (Function.eval t)).real {r})) :
    let p := fun t r => (μ.map (Function.eval t)).real {r}
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun m => directInformation (wordFrequency x m)) atTop (𝓝 (directInformation p)) ∧
      directInformation p = univ.expect (divergenceToPool p) ∧
      Tendsto (fun m => wordEntropy (fun r => univ.expect fun t => wordFrequency x m t r)) atTop
        (𝓝 (wordEntropy (fun r => univ.expect fun t => p t r))) ∧
      TendstoUniformly (fun m t => wordEntropy (wordFrequency x m t))
        (fun t => wordEntropy (p t)) atTop ∧
      TendstoUniformly (fun m => divergenceToPool (wordFrequency x m))
        (divergenceToPool p) atTop := by
  let p := fun t r => (μ.map (Function.eval t)).real {r}
  have hp (t : T) (r : W) : p t r ∈ Set.Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg, by simp [p]⟩
  let n : ℝ := Fintype.card T
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos (α := T)
  have ps (t : T) : Summable (fun r => negMulLog (p t r)) := hH t
  have rows := ae_all_iff.2 fun t => row_limits μ t (hH t)
  filter_upwards [rows] with x hx
  let e := wordFrequency x
  let q := fun r => univ.expect fun t => p t r
  let Q := fun m r => univ.expect fun t => e m t r
  have he m t r := frequency_mem x m t r
  have hf t r := (hx t).1 r
  have hq r : Tendsto (fun m => Q m r) atTop (𝓝 (q r)) := mean_tendsto fun t => hf t r
  have ep m t : Summable fun r => negMulLog (e m t r) := by
    simpa only [negMulLog, neg_mul, mul_neg] using
      (weighted_frequency x m t (fun r => -log (e m t r))).summable
  have ec m t : Summable fun r => crossTerm (e m t r) (Q m r) :=
    (weighted_frequency x m t _).summable
  have pm t : Summable (p t) :=
    ENNReal.summable_toReal (μ.map (Function.eval t)).toPMF.tsum_coe_ne_top
  have pc t : Summable fun r => crossTerm (p t r) (q r) := by
    apply Summable.of_nonneg_of_le _ _ ((hH t).add ((pm t).mul_right (log n))) <;> intro r
    all_goals obtain ⟨hy, hxy⟩ := pool_bounds (fun u => p u r) (fun u => hp u r) t
    · exact (cross_bounds (hp t r).1 hy hn hxy).1
    · exact (cross_bounds (hp t r).1 hy hn hxy).2
  have cross t : Tendsto (fun m => ∑' r, crossTerm (e m t r) (Q m r)) atTop
      (𝓝 (∑' r, crossTerm (p t r) (q r))) := by
    let g := fun m r => negMulLog (e m t r) + e m t r * log n
    let b := fun r => negMulLog (p t r) + p t r * log n
    have em m : Summable (fun r => e m t r * log n) := (weighted_frequency x m t _).summable
    have bm := (pm t).mul_right (log n)
    have hb : ∑' r, p t r = 1 := by
      have hi := integral_countable (μ := μ.map (Function.eval t)) (integrable_const (1 : ℝ))
      simpa [p] using hi.symm
    have hmass : Tendsto (fun m => ∑' r, e m t r * log n) atTop (𝓝 (∑' r, p t r * log n)) := by
      rw [tsum_mul_right, hb, one_mul]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with m hm
      rw [(weighted_frequency x m t (fun _ => log n)).tsum_eq]
      simp [nsmul_eq_mul, Nat.ne_of_gt hm]
    apply moving_majorant (g := g) (b := b)
    · intro m r
      obtain ⟨hy, hxy⟩ := pool_bounds (fun u => e m u r) (fun u => he m u r) t
      exact (cross_bounds (he m t r).1 hy hn hxy).1
    · intro m r
      obtain ⟨hy, hxy⟩ := pool_bounds (fun u => e m u r) (fun u => he m u r) t
      exact (cross_bounds (he m t r).1 hy hn hxy).2
    · intro r
      by_cases hz : q r = 0
      · have hle := (pool_bounds (fun u => p u r) (fun u => hp u r) t).2
        change p t r ≤ n * q r at hle
        rw [hz, mul_zero] at hle
        have hzero := le_antisymm hle (hp t r).1
        simp [crossTerm, e, hzero, (hx t).2.2 r hzero]
      · exact (hf t r).mul ((continuousAt_log hz).tendsto.comp (hq r)).neg
    · exact fun r =>
        (continuous_negMulLog.continuousAt.tendsto.comp (hf t r)).add ((hf t r).mul_const _)
    · exact fun m => (ep m t).add (em m)
    · exact (hH t).add bm
    · have hadd m := (ep m t).tsum_add (em m)
      simpa only [g, b, hadd, (ps t).tsum_add bm, wordEntropy] using
        ((hx t).2.1.add hmass)
  obtain ⟨hpool, hdiv⟩ := pool_algebra hp hH pc
  have halg m := pool_algebra (he m) (ep m) (ec m)
  have total := mean_tendsto cross
  have htotal : Tendsto (fun m => wordEntropy (Q m)) atTop (𝓝 (wordEntropy q)) := by
    change Tendsto _ atTop (𝓝 (wordEntropy (fun r => univ.expect fun t => p t r)))
    rw [hpool]
    exact total.congr fun m => (halg m).1.symm
  refine ⟨htotal.sub (mean_tendsto fun t => (hx t).2.1), information_identity hp hH pc,
    htotal, uniform_of_finite fun t => (hx t).2.1, uniform_of_finite fun t => ?_⟩
  change Tendsto (fun m => divergenceToPool (e m) t) atTop (𝓝 (divergenceToPool p t))
  rw [hdiv t]
  exact ((cross t).sub (hx t).2.1).congr fun m => ((halg m).2 t).symm

end Neuroscience.DirectMethod
