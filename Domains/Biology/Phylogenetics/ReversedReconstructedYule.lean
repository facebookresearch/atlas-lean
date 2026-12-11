/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.Distributions.BinomialEventCount
public import MathlibExt.Probability.Distributions.BetaOrderStatistic
import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Data.Nat.Choose.Cast
public import Domains.Biology.PopulationGenetics.Coalescent.Topology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Two clocks for the reversed reconstructed birth–death process

Starting at the present with the sampled lineages, use the independent-death representation of
Ignatieva, Hein and Jenkins, §1.2. Each lineage has a unit exponential threshold for its integrated
death rate. This constructs the process *from the rate*, without defining it by the claimed time
change. The topology is the independent random-joining history; the final death is the origin,
not a merger of a pair. Time runs backwards in both models.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Statistics.Measurement (orderStatistic)
open MathlibExt.Biology.PopulationGenetics.Coalescent
  (LineagePair RankedHistory randomJoining card_lineagePair)

namespace Phylogenetics.Reconstructed

/-- Parameters of a supercritical linear birth–death process with Bernoulli sampling.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§1.2 and 3. -/
structure Parameters where
  birth : ℝ
  death : ℝ
  sampling : Set.Ioc (0 : ℝ) 1
  death_nonneg : 0 ≤ death
  supercritical : death < birth

namespace Parameters

/-- The intrinsic growth rate `λ−μ`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.1). -/
def growth (p : Parameters) := p.birth - p.death

/-- The sampled birth rate `ψλ`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.6). -/
def sampledBirth (p : Parameters) := (p.sampling : ℝ) * p.birth

private theorem hr (p : Parameters) : 0 < p.growth := sub_pos.mpr p.supercritical
private theorem ha (p : Parameters) : 0 < p.sampledBirth :=
  mul_pos p.sampling.property.1 (p.death_nonneg.trans_lt p.supercritical)

/-- The reciprocal of single-lineage survival, `1 + ψλ/(λ−μ) (exp((λ−μ)t)−1)`.
The formula is total on the reals; it represents reciprocal survival for `t ≥ 0`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.1. -/
noncomputable def survivalDenominator (p : Parameters) (t : ℝ) : ℝ :=
  1 + p.sampledBirth / p.growth * (exp (p.growth * t) - 1)

private theorem one_le_denom (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ p.survivalDenominator t := by
  exact le_add_of_nonneg_right (mul_nonneg (div_pos p.ha p.hr).le
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg p.hr.le ht))))

private theorem denom_pos (p : Parameters) {t : ℝ} (ht : 0 ≤ t) : 0 < p.survivalDenominator t :=
  zero_lt_one.trans_le (p.one_le_denom ht)

/-- The per-lineage death rate `ψλ exp((λ−μ)t) / (1 + ψλ/(λ−μ) (exp((λ−μ)t)−1))`.
The rate is used at backward times `t ≥ 0`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (1.7). -/
noncomputable def rate (p : Parameters) (t : ℝ) : ℝ :=
  p.sampledBirth * exp (p.growth * t) / p.survivalDenominator t

/-- The Yule clock `g(t) = log(1 + ψλ/(λ−μ) (exp((λ−μ)t)−1))`.
It converts nonnegative backward time to unit-rate time.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eqs. (3.1), (3.4). -/
noncomputable def clock (p : Parameters) (t : ℝ) : ℝ := log (p.survivalDenominator t)

/-- The inverse clock `h(u) = log(1 + (λ−μ)/(ψλ) (exp(u)−1)) / (λ−μ)`.
The expression is total; the inverse relation is on the nonnegative half-line.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.4). -/
noncomputable def inverseClock (p : Parameters) (u : ℝ) : ℝ :=
  log (1 + p.growth / p.sampledBirth * (exp u - 1)) / p.growth

private theorem clock_nonneg (p : Parameters) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ p.clock t :=
  log_nonneg (p.one_le_denom ht)

private theorem inverse_arg (p : Parameters) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ 1 + p.growth / p.sampledBirth * (exp u - 1) :=
  le_add_of_nonneg_right (mul_nonneg (div_pos p.hr p.ha).le (sub_nonneg.mpr (one_le_exp hu)))

private theorem inverse_nonneg (p : Parameters) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ p.inverseClock u :=
  div_nonneg (log_nonneg (p.inverse_arg hu)) p.hr.le

private theorem clock_strictMono (p : Parameters) : StrictMonoOn p.clock (Ici 0) := by
  intro s hs t _ hst
  apply log_lt_log (p.denom_pos hs)
  unfold survivalDenominator
  have h := mul_lt_mul_of_pos_left (sub_lt_sub_right (exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left hst p.hr)) 1) (div_pos p.ha p.hr)
  linarith

private theorem cancel_affine {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) :
    1 + a / b * (1 + b / a * (x - 1) - 1) = x := by
  field_simp
  ring

/-- The two explicit clocks are mutual inverses: `h(g(t)) = t` and `g(h(u)) = u`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Times: `t ≥ 0`, respectively `u ≥ 0`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.4). -/
theorem clock_inverses (p : Parameters) :
    (∀ t, 0 ≤ t → p.inverseClock (p.clock t) = t) ∧
    (∀ u, 0 ≤ u → p.clock (p.inverseClock u) = u) := by
  constructor
  · intro t ht
    rw [inverseClock, clock, exp_log (p.denom_pos ht)]
    rw [survivalDenominator, cancel_affine p.hr.ne' p.ha.ne', log_exp,
      mul_div_cancel_left₀ _ p.hr.ne']
  · intro u hu
    unfold clock survivalDenominator inverseClock
    rw [mul_div_cancel₀ _ p.hr.ne', exp_log (zero_lt_one.trans_le (p.inverse_arg hu))]
    rw [cancel_affine p.ha.ne' p.hr.ne', log_exp]

/-- The derivative of the explicit clock is the reconstructed per-lineage rate.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Time: `t ≥ 0`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eqs. (1.7), (3.1). -/
theorem hasDerivAt_clock (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt p.clock (p.rate t) t := by
  have hd := (((((hasDerivAt_id' t).const_mul p.growth).exp.sub_const 1).const_mul
    (p.sampledBirth / p.growth)).const_add 1).log (p.denom_pos ht).ne'
  apply hd.congr_deriv
  unfold rate survivalDenominator
  field_simp [p.hr.ne']

/-- The integral of the per-lineage rate from `s` to `t` equals `g(t) − g(s)`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Times: `0 ≤ s ≤ t`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.1). -/
theorem integral_rate (p : Parameters) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x in s..t, p.rate x = p.clock t - p.clock s := by
  have hc : ContinuousOn p.rate (Icc s t) := by
    unfold rate
    have h : Continuous (fun x : ℝ => p.sampledBirth * exp (p.growth * x)) := by fun_prop
    exact h.continuousOn.div
      (by unfold survivalDenominator; fun_prop) (fun _ hx => (p.denom_pos (hs.trans hx.1)).ne')
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable_of_Icc hst)
  rw [uIcc_of_le hst]
  exact fun x hx => p.hasDerivAt_clock (hs.trans hx.1)

private theorem clock_zero (p : Parameters) : p.clock 0 = 0 := by simp [clock, survivalDenominator]

/-- Per-lineage survival from the present is
`exp(−∫₀ᵗ m) = 1 / (1 + ψλ/(λ−μ) (exp((λ−μ)t)−1))`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Time: `t ≥ 0`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.1, following Eq. (3.1). -/
theorem lineage_survival (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    exp (-(∫ x in (0 : ℝ)..t, p.rate x)) =
      1 / (1 + p.sampledBirth / p.growth * (exp (p.growth * t) - 1)) := by
  rw [p.integral_rate le_rfl ht, p.clock_zero, sub_zero, clock, exp_neg,
    exp_log (p.denom_pos ht), one_div, survivalDenominator]

/-- Replace the sampling probability by `1`, keeping the birth and death rates.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.2.1. -/
def complete (p : Parameters) : Parameters := {p with sampling := ⟨1, zero_lt_one, le_rfl⟩}

/-- The complete-sampling clock is `log(1 + ψ (exp((λ−μ)t)−1)) / (λ−μ)`.
The time transformation is used at `t ≥ 0`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.7). -/
noncomputable def samplingClock (p : Parameters) (t : ℝ) : ℝ :=
  log (1 + (p.sampling : ℝ) * (exp (p.growth * t) - 1)) / p.growth

private theorem sampling_arg (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ 1 + (p.sampling : ℝ) * (exp (p.growth * t) - 1) :=
  le_add_of_nonneg_right (mul_nonneg p.sampling.property.1.le
    (sub_nonneg.mpr (one_le_exp (mul_nonneg p.hr.le ht))))

private theorem sampling_nonneg (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ p.samplingClock t := div_nonneg (log_nonneg (p.sampling_arg ht)) p.hr.le

private theorem clock_complete (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    p.complete.clock (p.samplingClock t) = p.clock t := by
  unfold clock survivalDenominator samplingClock
  change log (1 + (1 * p.birth) / p.growth * (exp (p.growth * (_ / p.growth)) - 1)) = _
  rw [mul_div_cancel₀ _ p.hr.ne', exp_log (zero_lt_one.trans_le (p.sampling_arg ht))]
  congr 1
  dsimp only [sampledBirth]
  ring

end Parameters

/-- Count the surviving lineages with thresholds `z₁,…,zₙ`: precisely those with `zᵢ > u`.
The thresholds are independent unit exponentials for the time-reversed rate-one Yule process.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§2.1, 2.3. -/
noncomputable def survivors {n : ℕ} (z : Fin n → ℝ) (u : ℝ) : ℕ :=
  {i | u < z i}.ncard

/-- The reversed count at backward time `t ≥ 0`: retain lineage `i` precisely when its
unit exponential threshold exceeds the integral of its per-lineage rate from `0` to `t`.
The count is defined for any threshold vector; the model uses independent thresholds.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§1.2, 2.1, 3.1.3. -/
noncomputable def reconstructed {n : ℕ} (p : Parameters) (z : Fin n → ℝ) (t : ℝ) : ℕ :=
  survivors z (∫ x in (0 : ℝ)..t, p.rate x)

/-- Both time changes hold path by path under shared thresholds: `Xψ(t) = Y(g(t))`,
`Xψ(h(t)) = Y(t)`, and `Xψ(t) = X₁(g₂(t))`, for every sample size and threshold vector.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Time: `t ≥ 0`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eqs. (3.4), (3.7). -/
theorem time_rescaling {n : ℕ} (p : Parameters) (z : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    reconstructed p z t = survivors z (p.clock t) ∧
    reconstructed p z (p.inverseClock t) = survivors z t ∧
    reconstructed p z t = reconstructed p.complete z (p.samplingClock t) := by
  simp only [reconstructed, p.integral_rate le_rfl ht,
    p.integral_rate le_rfl (p.inverse_nonneg ht),
    p.complete.integral_rate le_rfl (p.sampling_nonneg ht), Parameters.clock_zero, sub_zero,
    p.clock_inverses.2 t ht, p.clock_complete ht, and_self]

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- The threshold law for `n` lineages is the product of `n` independent rate-one exponential
laws (including the empty product). A threshold is accumulated hazard, not calendar time.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§2.1–2.3 and 3.1.3. -/
noncomputable def thresholdLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => expMeasure 1

private instance threshold_probability (n : ℕ) : IsProbabilityMeasure (thresholdLaw n) := by
  unfold thresholdLaw
  infer_instance

private theorem measurable_survivors (n : ℕ) (u : ℝ) :
    Measurable (fun z : Fin n → ℝ => survivors z u) := by
  classical
  have h : (fun z : Fin n → ℝ => survivors z u) =
      fun z => ∑ i, if u < z i then 1 else (0 : ℕ) := by
    funext z
    simp only [survivors, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  rw [h]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply i)) measurable_const measurable_const

/-- The joint law of the entire nonnegative-time count path and ranked history is the
Yule law on the `g` clock, for any sample size. Only times change, not the ranked history.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Threshold law: independent unit exponentials.
History law: independent of the thresholds, with uniform random joining at every merger.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.2 and Algorithm 1. -/
theorem reconstructed_path_law (p : Parameters) (n : ℕ) :
    let P := (thresholdLaw n).prod (randomJoining n)
    HasLaw (fun w : (Fin n → ℝ) × RankedHistory n =>
      ((fun t : Ici (0 : ℝ) => reconstructed p w.1 t), w.2))
      (P.map (fun w => ((fun t : Ici (0 : ℝ) => survivors w.1 (p.clock t)), w.2))) P := by
  dsimp only
  have h : (fun w : (Fin n → ℝ) × RankedHistory n =>
      ((fun t : Ici (0 : ℝ) => reconstructed p w.1 t), w.2)) =
      fun w => ((fun t : Ici (0 : ℝ) => survivors w.1 (p.clock t)), w.2) := by
    funext w
    exact congrArg (fun f : Ici (0 : ℝ) → ℕ => (f, w.2))
      (funext fun t => (time_rescaling p w.1 t.property).1)
  rw [h]
  exact ⟨((Measurable.of_eval fun t : Ici (0 : ℝ) => (measurable_survivors n (p.clock t)).comp
    measurable_fst).prodMk measurable_snd).aemeasurable, rfl⟩

/-- The `(k+1)`-st event is the first nonnegative time with at least `k+1` deaths.
It equals `h` of the `(k+1)`-st smallest threshold, including ties.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Thresholds: every `zᵢ ≥ 0`.
Index: `0 ≤ k < n`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§3.1.2–3.1.3, Algorithm 1. -/
theorem event_time_isLeast {n : ℕ} (p : Parameters) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i)
    (k : Fin n) : IsLeast {t : ℝ | 0 ≤ t ∧ k.val + 1 ≤ n - reconstructed p z t}
      (p.inverseClock (orderStatistic z k)) := by
  have hu : 0 ≤ orderStatistic z k := hz _
  have hh := p.inverse_nonneg hu
  have h (t : ℝ) (ht : 0 ≤ t) : k.val + 1 ≤ n - reconstructed p z t ↔
      p.inverseClock (orderStatistic z k) ≤ t := by
    rw [← p.clock_strictMono.le_iff_le hh ht, p.clock_inverses.2 _ hu,
      orderStatistic_le_iff, (time_rescaling p z ht).1]
    have hset : ({i | p.clock t < z i} : Set (Fin n))ᶜ =
        ↑(univ.filter fun i => z i ≤ p.clock t) := by ext i; simp
    rw [survivors, ← Set.ncard_coe_finset, ← hset, Set.ncard_compl _, Nat.card_fin]
  exact ⟨⟨hh, (h _ hh).2 le_rfl⟩, fun t ht => (h t ht.1).1 ht.2⟩

private theorem exp_threshold_cdf (n : ℕ) (i : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    (thresholdLaw n).real {z | z i ≤ u} = 1 - exp (-u) := by
  change (Measure.pi fun _ : Fin n => expMeasure 1).real (Function.eval i ⁻¹' Iic u) = _
  rw [← map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic,
    (measurePreserving_eval (fun _ : Fin n => expMeasure 1) i).map_eq, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one, ite_eq_left hu, one_mul]

/-- The probability of at least `k` events by `t` is the binomial upper tail at
`1−exp(−g(t))`, also for `k = 0` or `k > n`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Time: `t ≥ 0`.
Threshold law: `n` independent unit exponentials.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§2.1 and 3.1.1, Eq. (2.1). -/
theorem event_cdf (p : Parameters) (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (thresholdLaw n).real {z | k ≤ n - reconstructed p z t} =
      binomTail n k (1 - exp (-p.clock t)) := by
  let E (i : Fin n) : Set (Fin n → ℝ) := {z | z i ≤ p.clock t}
  have hE (i : Fin n) : MeasurableSet (E i) := measurable_pi_apply i measurableSet_Iic
  have hind : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) => z i) (thresholdLaw n) :=
    iIndepFun_pi (μ := fun _ => expMeasure 1) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hI : iIndepSet E (thresholdLaw n) := (iIndepSet_iff_meas_biInter hE).2 fun s =>
    hind.measure_inter_preimage_eq_mul s (sets := fun _ => Iic (p.clock t))
      (fun _ _ => measurableSet_Iic)
  rw [← hI.measureReal_le_ncard hE (fun i => exp_threshold_cdf n i (p.clock_nonneg ht)) k]
  congr 1
  ext z
  have hset : {i | z ∈ E i} = ({i : Fin n | p.clock t < z i} : Set (Fin n))ᶜ := by
    ext i
    simp [E]
  simp only [mem_ofPred_eq, (time_rescaling p z ht).1, survivors, hset]
  rw [Set.ncard_compl _, Nat.card_fin]

/-- The origin is reached when all lineages have died. Its CDF is `(1−exp(−g(t)))ⁿ`,
including the empty sample, which has already reached zero.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Time: `t ≥ 0`.
Threshold law: `n` independent unit exponentials.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (2.2) and §3.1.1. -/
theorem origin_cdf (p : Parameters) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (thresholdLaw n).real {z | reconstructed p z t = 0} = (1 - exp (-p.clock t)) ^ n := by
  have h : {z : Fin n → ℝ | reconstructed p z t = 0} = {z | n ≤ n - reconstructed p z t} := by
    ext z
    have hb : reconstructed p z t ≤ n := by
      simpa only [reconstructed, survivors, Nat.card_fin] using
        (Set.ncard_le_card (s := {i : Fin n | (∫ x in (0 : ℝ)..t, p.rate x) < z i}))
    simp only [mem_ofPred_eq]
    omega
  rw [h, event_cdf p n n ht]
  simp [binomTail]

/-- The derivative on `[0,∞)` of the `k`-th event CDF is
`C(n,k) k m(t) (1−exp(−g(t)))^(k−1) exp(−g(t))^(n−k+1)`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Index: `1 ≤ k ≤ n`.
Time: `t ≥ 0`.
Threshold law: `n` independent unit exponentials.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eqs. (2.4), (3.3). -/
theorem event_density (p : Parameters) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (thresholdLaw n).real {z | k ≤ n - reconstructed p z s})
      (n.choose k * (k : ℝ) * p.rate t * (1 - exp (-p.clock t)) ^ (k - 1) *
        exp (-p.clock t) ^ (n - k + 1)) (Ici 0) t := by
  have hd := (hasDerivAt_binomTail hk hkn (1 - exp (-p.clock t))).comp t
    ((p.hasDerivAt_clock ht).neg.exp.const_sub 1)
  have hc : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hk] at h
    exact_mod_cast h
  apply (hd.congr_deriv ?_).hasDerivWithinAt.congr_of_mem
    (fun x hx => event_cdf p n k hx) ht
  simp only [hc, pow_succ, Pi.neg_apply, sub_sub_cancel]
  ring

/-- The next event from time `s` with Yule holding draw `e` is `h(g(s)+max(0,e))`.
The holding kernel is used at `s ≥ 0`; negative draws are off the exponential support.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§2.2–2.3 and Algorithm 1. -/
noncomputable def nextEvent (p : Parameters) (s e : ℝ) : ℝ :=
  p.inverseClock (p.clock s + max 0 e)

/-- A fresh `Exp(j)` draw places the next event after `t` with probability
`exp(−j ∫ₛᵗ m)`: the holding kernel for total rate `j m(t)`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Lineage count: `j ≥ 1`.
Times: `0 ≤ s ≤ t`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§2.1–2.3 and 3.1.2. -/
theorem nextEvent_survival (p : Parameters) {j : ℕ} (hj : 0 < j) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (expMeasure j).real {e | t < nextEvent p s e} = exp (-(j * ∫ x in s..t, p.rate x)) := by
  have hrate : (0 : ℝ) < j := by exact_mod_cast hj
  let := isProbabilityMeasure_expMeasure hrate
  have hd : 0 ≤ p.clock t - p.clock s :=
    sub_nonneg.mpr (p.clock_strictMono.monotoneOn hs (hs.trans hst) hst)
  have hset : {e | t < nextEvent p s e} = Ioi (p.clock t - p.clock s) := by
    ext e
    have he := add_nonneg (p.clock_nonneg hs) (le_max_left 0 e)
    change t < p.inverseClock (p.clock s + max 0 e) ↔ _
    rw [← p.clock_strictMono.lt_iff_lt (hs.trans hst) (p.inverse_nonneg he),
      p.clock_inverses.2 _ he, Set.mem_Ioi, ← sub_lt_iff_lt_add', lt_max_iff]
    simp [not_lt.mpr hd]
  rw [hset, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hrate, ite_eq_left hd, sub_sub_cancel, p.integral_rate hs hst]

private theorem fold_event_times (p : Parameters) (l : List ℝ) (hl : ∀ e ∈ l, 0 ≤ e)
    {s : ℝ} (hs : 0 ≤ s) : l.foldl (nextEvent p) s = p.inverseClock (p.clock s + l.sum) := by
  induction l generalizing s with
  | nil => simp [p.clock_inverses.1 s hs]
  | cons e l ih =>
    have he := hl e List.mem_cons_self
    have h := add_nonneg (p.clock_nonneg hs) he
    have hn : nextEvent p s e = p.inverseClock (p.clock s + e) := by simp [nextEvent, he]
    rw [List.foldl_cons, hn, ih (fun a ha => hl a (List.mem_cons_of_mem e ha)) (p.inverse_nonneg h),
      p.clock_inverses.2 _ h, List.sum_cons, add_assoc]

/-- Starting from time zero, iterating the holding kernel has the same joint law of
event times and calendar waits as taking `h` of every prefix sum and differencing consecutive
transformed sums. The empty prefix is the present, the last event the origin. Clamping each
draw below at zero does not alter it on its support.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Draws: independent exponentials of rates `n,n−1,…,1`, in that order.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.2, Algorithm 1. -/
theorem joint_event_times (p : Parameters) (n : ℕ) :
    let P := Measure.pi (fun i : Fin n => expMeasure ((n - (i : ℕ) : ℕ) : ℝ))
    let waits := fun (z : Fin n → ℝ) (k : Fin (n + 1)) =>
      ((List.finRange n).take k).map (fun i => max 0 (z i))
    let record := fun f : Fin (n + 1) → ℝ => (f, fun i : Fin n => f i.succ - f i.castSucc)
    IsProbabilityMeasure P ∧ HasLaw (fun z => record (fun k => (waits z k).foldl (nextEvent p) 0))
      (P.map (fun z => record (fun k => p.inverseClock (waits z k).sum))) P := by
  dsimp only
  constructor
  · have (i : Fin n) : IsProbabilityMeasure (expMeasure ((n - (i : ℕ) : ℕ) : ℝ)) :=
      isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt))
    infer_instance
  · have h (l : List (Fin n)) (z : Fin n → ℝ) :
        (l.map (fun i => max 0 (z i))).foldl (nextEvent p) 0 =
          p.inverseClock (l.map (fun i => max 0 (z i))).sum := by
      rw [fold_event_times p _ _ (le_refl 0), p.clock_zero, zero_add]
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact le_max_left _ _
    simp only [h]
    have hm (l : List (Fin n)) : Measurable fun z : Fin n → ℝ =>
        (l.map (fun i => max 0 (z i))).sum := by
      induction l with
      | nil => simpa only [List.map_nil, List.sum_nil] using
          (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))
      | cons i l ih =>
        simp only [List.map_cons, List.sum_cons]
        fun_prop
    have hi : Measurable p.inverseClock := by unfold Parameters.inverseClock; fun_prop
    have H (k : Fin (n + 1)) := hi.comp (hm ((List.finRange n).take k))
    apply hasLaw_map
    exact ((Measurable.of_eval H).prodMk (Measurable.of_eval fun i : Fin n =>
      (H i.succ).sub (H i.castSucc))).aemeasurable

/-- Two parameter triples give identical reconstructed counts at every time under the
same threshold vector, for every sample size. The formulas agree even outside the physical
half-line; the process interpretation is for nonnegative times.
Rates: `0 ≤ μ < λ` for both triples.
Sampling: `0 < ψ ≤ 1` for both triples.
Growth: the two values of `λ−μ` are equal.
Sampled birth rate: the two values of `ψλ` are equal.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eqs. (1.7), (3.6). -/
theorem parameter_symmetry {p q : Parameters} (hr : p.growth = q.growth)
    (ha : p.sampledBirth = q.sampledBirth) {n : ℕ} (z : Fin n → ℝ) :
    reconstructed p z = reconstructed q z := by
  have h : p.rate = q.rate := by
    funext x
    simp only [Parameters.rate, Parameters.survivalDenominator, hr, ha]
  funext t
  simp only [reconstructed, h]

/-- Conditional survival of a tagged pendant edge with `j` lineages remaining from a sample
of `n ≥ 2`: multiply `C(k−1,2)/C(k,2)` for the mergers from `k = n` down to `max(j,1)+1`.
Among the `C(k,2)` possible merging pairs exactly `C(k−1,2)` avoid the tagged lineage. The
last transition, from one lineage to zero, is the origin rather than a pair merger.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Algorithm 1 and Proposition 3.1;
the conditional product is derived here from uniform random joining. -/
def pendantUnmerged (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => if n + 1 ≤ max 1 j then 1 else
      (n.choose 2 : ℝ) / ((n + 1).choose 2 : ℝ) * pendantUnmerged j n

private theorem pendantUnmerged_eq {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ n) :
    pendantUnmerged j n = (j.choose 2 : ℝ) / (n.choose 2 : ℝ) := by
  induction n, hn using Nat.le_induction generalizing j with
  | base => interval_cases j <;> norm_num [pendantUnmerged]
  | succ n hn ih =>
    by_cases h : j ≤ n
    · rw [pendantUnmerged, ite_eq_right (by omega), ih j h]
      have h₁ : (n.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
      have h₂ : ((n + 1).choose 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      field_simp
    · have he : j = n + 1 := by omega
      subst j
      rw [pendantUnmerged, ite_eq_left (le_max_right _ _), div_self]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

private theorem pair_avoid_mass (m : ℕ) (x : Fin m) :
    (uniformOn (Set.univ : Set (LineagePair m))).real
      {s | x ∉ s.val} = ((m - 1).choose 2 : ℝ) / m.choose 2 := by
  classical
  let A : Set (LineagePair m) := {s | x ∉ s.val}
  let B := (Finset.univ.erase x).powersetCard 2
  let e : A ≃ ↥B := {
    toFun := fun s => ⟨s.val.val, Finset.mem_powersetCard.mpr ⟨fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => s.property (h ▸ hi), Finset.mem_univ _⟩, s.val.property⟩⟩
    invFun := fun s => ⟨⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩, fun h =>
      (Finset.notMem_erase x _) ((Finset.mem_powersetCard.mp s.property).1 h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hcard : A.ncard = (m - 1).choose 2 := by
    calc A.ncard = Fintype.card A := Nat.card_eq_fintype_card
         _ = Fintype.card ↥B := Fintype.card_congr e
         _ = _ := by rw [Fintype.card_coe B]; simp [B]
  change (uniformOn Set.univ).real A = _
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finite A (Set.toFinite _),
    ← Set.ncard_eq_toFinset_card, hcard, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, card_lineagePair]

private def pairFactor (j m : ℕ) : ℝ :=
  if j < m then ((m - 1).choose 2 : ℝ) / m.choose 2 else 1

private theorem pairFactor_prod (j n : ℕ) :
    (∏ i : Fin (n - 1), pairFactor j (n - (i : ℕ))) = pendantUnmerged j n := by
  induction n with
  | zero => simp [pendantUnmerged]
  | succ n ih =>
    cases n with
    | zero => simp [pendantUnmerged]
    | succ m =>
      change (∏ i : Fin (m + 1), pairFactor j (m + 2 - (i : ℕ))) = _
      rw [Fin.prod_univ_succ]
      have hsub (i : Fin m) : m + 2 - (i.val + 1) = m + 1 - i.val := by omega
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, hsub]
      change pairFactor j (m + 2) * (∏ i : Fin m, pairFactor j (m + 1 - (i : ℕ))) = _
      rw [show (∏ i : Fin m, pairFactor j (m + 1 - (i : ℕ))) = pendantUnmerged j (m + 1) from ih]
      by_cases h : j < m + 2
      · conv_rhs => rw [pendantUnmerged, ite_eq_right (by omega)]
        rw [pairFactor, ite_eq_left h, show m + 2 - 1 = m + 1 by omega]
      · simp [pairFactor, h, pendantUnmerged, show m + 2 ≤ max 1 j by omega,
          show m + 1 ≤ max 1 j by omega]

/-- Ranked histories in which tip zero has not merged by the time `j` of `n` lineages remain:
every earlier chosen pair omits index zero. Its block keeps index zero under the smaller-index
relabeling, so it suffices to test that index in each of the first `n−j` pair choices.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Algorithm 1; derived here using
uniform random joining. -/
def unmergedHistories (n j : ℕ) : Set (RankedHistory n) :=
  Set.univ.pi (fun i => if j < n - (i : ℕ) then
    {s | (⟨0, by have := i.isLt; omega⟩ : Fin (n - (i : ℕ))) ∉ s.val} else Set.univ)

private theorem unmergedHistories_mass (n j : ℕ) :
    (randomJoining n).real (unmergedHistories n j) = pendantUnmerged j n := by
  rw [measureReal_def, randomJoining, unmergedHistories, Measure.pi_pi, ENNReal.toReal_prod,
    ← pairFactor_prod j n]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : j < n - (i : ℕ)
  · simp only [ite_eq_left h, pairFactor]
    exact pair_avoid_mass (n - (i : ℕ)) ⟨0, by have := i.isLt; omega⟩
  · simp [h, pairFactor]

/-- The tagged pendant-edge CDF is one minus the probability that the marked tip is
still unmerged at the observed count, under independent exponential thresholds and random
joining. Equivalently it is `1 − E[pendantUnmerged(Xψ(t), n)]`. Any tip can be labeled zero.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Interpretation: `n ≥ 2` tips and `t ≥ 0`; the definition is total.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Algorithm 1 and Proposition 3.1. -/
noncomputable def pendantCDF (p : Parameters) (n : ℕ) (t : ℝ) : ℝ :=
  1 - ((thresholdLaw n).prod (randomJoining n)).real
    {w | w.2 ∈ unmergedHistories n (reconstructed p w.1 t)}

private theorem survivor_count_law (p : Parameters) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let q : unitInterval := ⟨exp (-p.clock t), (exp_pos _).le,
      exp_le_one_iff.mpr (neg_nonpos.mpr (p.clock_nonneg ht))⟩
    HasLaw (fun z : Fin n → ℝ => reconstructed p z t) (binomial n q) (thresholdLaw n) := by
  dsimp only
  let E (i : Fin n) : Set (Fin n → ℝ) := {z | p.clock t < z i}
  have hE (i : Fin n) : MeasurableSet (E i) := measurable_pi_apply i measurableSet_Ioi
  have hind : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) => z i) (thresholdLaw n) :=
    iIndepFun_pi (μ := fun _ => expMeasure 1) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hI : iIndepSet E (thresholdLaw n) := (iIndepSet_iff_meas_biInter hE).2 fun s =>
    hind.measure_inter_preimage_eq_mul s (sets := fun _ => Ioi (p.clock t))
      (fun _ _ => measurableSet_Ioi)
  have hp (i : Fin n) : (thresholdLaw n).real (E i) = exp (-p.clock t) := by
    have he : E i = {z | z i ≤ p.clock t}ᶜ := by ext z; simp [E]
    rw [he, measureReal_compl (measurableSet_le (measurable_pi_apply i) measurable_const),
      probReal_univ, exp_threshold_cdf n i (p.clock_nonneg ht), sub_sub_cancel]
  exact (hI.hasLaw_ncard_binomial hE hp).congr
    (ae_of_all _ fun z => (time_rescaling p z ht).1)

private theorem pendantCDF_eq (p : Parameters) {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    pendantCDF p n t = 1 - exp (-p.clock t) ^ 2 := by
  let X (z : Fin n → ℝ) : ℝ := reconstructed p z t
  have hmoment := integral_mul_sub_one_of_hasLaw_binomial
    ((hasLaw_map (X := (Nat.cast : ℕ → ℝ)) (by fun_prop)).fun_comp (survivor_count_law p n ht))
  have hm : (∫ z, X z * (X z - 1) ∂thresholdLaw n) =
      (n : ℝ) * (n - 1) * exp (-p.clock t) ^ 2 := hmoment
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let E : Set ((Fin n → ℝ) × RankedHistory n) :=
    {w | w.2 ∈ unmergedHistories n (reconstructed p w.1 t)}
  have hE : MeasurableSet E :=
    (((measurable_survivors n (∫ x in (0 : ℝ)..t, p.rate x)).comp measurable_fst).prodMk
      measurable_snd) (Set.to_countable {a : ℕ × RankedHistory n |
        a.2 ∈ unmergedHistories n a.1}).measurableSet
  change 1 - (((thresholdLaw n).prod (randomJoining n)) E).toReal = _
  rw [Measure.prod_apply hE, ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (ae_of_all _ fun z => measure_lt_top (randomJoining n) (Prod.mk z ⁻¹' E))]
  congr 1
  calc
    _ = ∫ z, X z * (X z - 1) / ((n : ℝ) * (n - 1)) ∂thresholdLaw n := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      have hj : reconstructed p z t ≤ n := by
        simpa only [reconstructed, survivors, Nat.card_fin] using
          (Set.ncard_le_card {i : Fin n | (∫ x in (0 : ℝ)..t, p.rate x) < z i})
      change (randomJoining n).real (unmergedHistories n (reconstructed p z t)) =
        X z * (X z - 1) / _
      rw [unmergedHistories_mass, pendantUnmerged_eq hn _ hj,
        Nat.cast_choose_two, Nat.cast_choose_two]
      exact div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) _ _
    _ = _ := by
      rw [integral_div, hm]
      exact mul_div_cancel_left₀ _ (mul_ne_zero (by linarith) (by linarith))

/-- The tagged pendant-edge CDF has density
`2ψλ(λ−μ)³exp((λ−μ)t) / (ψλ exp((λ−μ)t) − (μ−λ(1−ψ)))³`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Sample size: `n ≥ 2`.
Time: `t ≥ 0`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Proposition 3.1. -/
theorem pendant_density (p : Parameters) {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (pendantCDF p n)
      (2 * p.sampledBirth * p.growth ^ 3 * exp (p.growth * t) /
        (p.sampledBirth * exp (p.growth * t) - (p.death - p.birth * (1 - p.sampling))) ^ 3)
      (Ici 0) t := by
  have hd := ((p.hasDerivAt_clock ht).neg.exp.pow 2).const_sub 1
  apply (hd.congr_deriv ?_).hasDerivWithinAt.congr_of_mem (fun x hx => pendantCDF_eq p hn hx) ht
  have hden : p.sampledBirth * exp (p.growth * t) - (p.death - p.birth * (1 - p.sampling)) =
      p.growth * p.survivalDenominator t := by
    unfold Parameters.survivalDenominator
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ p.hr.ne']
    unfold Parameters.growth Parameters.sampledBirth
    ring
  simp only [Pi.neg_apply, Nat.reduceSub, pow_one, hden, Parameters.clock, exp_neg,
    exp_log (p.denom_pos ht), Parameters.rate]
  field_simp [p.hr.ne', (p.denom_pos ht).ne']
  ring

/-! ### Exponential spacings of the actual ordered lineage thresholds -/

private def prefixSum {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ Finset.Iic i, w j

/-- The `i`-th spacing of a finite time vector: `xᵢ−xᵢ₋₁`, measuring the first from zero.
Index: `0 ≤ i < n`; the vector need not be increasing for the definition.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1. -/
def consecutiveGap {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - if h : i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩

private lemma gap_prefix {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    consecutiveGap (prefixSum w) i = w i := by
  classical
  have hi : Finset.Iic i = insert i (Finset.Iio i) := by ext j; simp [le_iff_lt_or_eq, or_comm]
  rw [consecutiveGap, prefixSum, hi, sum_insert (by simp)]
  split_ifs with h
  · have he : Finset.Iio i = ∅ := by ext j; simp [Fin.lt_def, h]
    simp [he]
  · have he : Finset.Iic (⟨i.val - 1, by omega⟩ : Fin n) = Finset.Iio i := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def]
      omega
    simp [prefixSum, he]

private lemma gap_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    consecutiveGap x i.succ = x i.succ - x i.castSucc := by
  simp [consecutiveGap, Fin.val_succ]
  rfl

private lemma gap_eq_iff {n : ℕ} {x y : Fin n → ℝ} :
    consecutiveGap x = consecutiveGap y ↔ x = y := by
  refine ⟨fun h => funext fun i => ?_, congrArg consecutiveGap⟩
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => simpa [consecutiveGap] using congrFun h 0
    | succ i ih =>
      have e := congrFun h i.succ
      simpa only [gap_succ, ih, sub_left_inj] using e

private lemma gap_sub {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    consecutiveGap (fun j => x j - y j) i = consecutiveGap x i - consecutiveGap y i := by
  simp only [consecutiveGap]
  split_ifs <;> ring

private lemma gaps_pos {n : ℕ} (x : Fin n → ℝ) :
    (∀ i, 0 < consecutiveGap x i) ↔ (∀ i, 0 < x i) ∧ StrictMono x := by
  cases n with
  | zero => simp [StrictMono]
  | succ n =>
    have h0 : consecutiveGap x 0 = x 0 := by simp [consecutiveGap]
    have hs := gap_succ x
    constructor
    · intro h
      have hm := Fin.strictMono_iff_lt_succ.mpr (fun i => sub_pos.mp ((hs i) ▸ h i.succ))
      exact ⟨fun i => (h0 ▸ h 0).trans_le (hm.monotone (Fin.zero_le i)), hm⟩
    · rintro ⟨hp, hm⟩ i
      refine Fin.cases (h0 ▸ hp 0) (fun j => ?_) i
      rw [hs, sub_pos]
      exact Fin.strictMono_iff_lt_succ.mp hm j

private lemma sum_prefix {n : ℕ} (w : Fin n → ℝ) :
    ∑ i, prefixSum w i = ∑ j, ((n - j.val : ℕ) : ℝ) * w j := by
  classical
  have hI (i : Fin n) : Finset.Iic i = univ.filter (fun j => j ≤ i) := by ext; simp
  simp_rw [prefixSum, hI, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun i : Fin n => j ≤ i) = Finset.Ici j := by ext; simp
  simp [h, Fin.card_Ici, nsmul_eq_mul]

private lemma exp_tail {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (expMeasure r).real (Ioi t) = exp (-(r * max 0 t)) := by
  let := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hr]
  by_cases h : 0 ≤ t
  · simp [h]
  · simp [h, max_eq_left (le_of_not_ge h)]

private lemma residual_shift {a : ℝ} (ha : 0 ≤ a) :
    ((expMeasure 1).restrict (Ioi a)).map (fun x => x - a) =
      ENNReal.ofReal (exp (-a)) • expMeasure 1 := by
  let c := ENNReal.ofReal (exp (-a))
  let μ := expMeasure 1
  have : IsFiniteMeasure (c • μ) := μ.smul_finite ENNReal.ofReal_ne_top
  change ((μ.restrict (Ioi a)).map _) = c • μ
  apply Measure.ext_of_Iic
  intro t
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic,
    measureReal_restrict_apply ((by fun_prop : Measurable (fun x : ℝ => x - a)) measurableSet_Iic),
    measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (exp_pos _).le]
  by_cases h : 0 ≤ t
  · have he : (fun x : ℝ => x - a) ⁻¹' Iic t ∩ Ioi a = Iic (a + t) \ Iic a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_sdiff]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    rw [he, measureReal_sdiff (Set.Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic]
    simp only [μ, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left ha, ite_eq_left h,
      ite_eq_left (add_nonneg ha h), one_mul, neg_add, exp_add]
    ring
  · have he : (fun x : ℝ => x - a) ⁻¹' Iic t ∩ Ioi a = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi,
        Set.notMem_empty, iff_false]
      rintro ⟨_, _⟩
      linarith
    rw [he]
    simp [μ, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, h]

private lemma joint_residual_shift {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ((thresholdLaw n).restrict (Set.univ.pi fun i => Ioi (b i))).map
      (fun x i => x i - b i) = (∏ i, ENNReal.ofReal (exp (-b i))) • thresholdLaw n := by
  unfold thresholdLaw
  rw [Measure.restrict_pi_pi, Measure.pi_map_pi (fun i => (by fun_prop :
    Measurable (fun x : ℝ => x - b i)).aemeasurable)]
  simp_rw [residual_shift (hb _)]
  have (i : Fin n) : IsFiniteMeasure (ENNReal.ofReal (exp (-b i)) • expMeasure 1) :=
    (expMeasure 1).smul_finite ENNReal.ofReal_ne_top
  apply Measure.pi_eq
  intro s _
  simp only [smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]

private def chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∀ i, a i < consecutiveGap (z ∘ σ) i}

private lemma measurable_chamber {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℝ) :
    MeasurableSet (chamber σ a) := by
  unfold chamber
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  unfold consecutiveGap
  split_ifs <;> exact measurableSet_lt measurable_const (by fun_prop)

private lemma chamber_sort {n : ℕ} {σ : Equiv.Perm (Fin n)} {a z : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hz : z ∈ chamber σ a) : σ = Tuple.sort z := by
  have hm := ((gaps_pos _).1 (fun i => (ha i).trans_lt (hz i))).2
  refine Tuple.eq_sort_iff.mpr ⟨hm.monotone, fun i j _ he => ?_⟩
  exact le_of_eq (congrArg σ (hm.injective he))

private lemma chamber_mass {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    thresholdLaw n (chamber σ a) =
      ENNReal.ofReal (exp (-(∑ i, ((n - i.val : ℕ) : ℝ) * a i))) *
        thresholdLaw n (chamber σ 0) := by
  let b := prefixSum a ∘ σ.symm
  have hb (i : Fin n) : 0 ≤ b i := Finset.sum_nonneg fun j _ => ha j
  have he (z : Fin n → ℝ) (i : Fin n) :
      consecutiveGap ((fun j => z j - b j) ∘ σ) i = consecutiveGap (z ∘ σ) i - a i := by
    change consecutiveGap (fun k => z (σ k) - prefixSum a (σ.symm (σ k))) i = _
    simp only [Equiv.symm_apply_apply, gap_sub, gap_prefix, Function.comp_def]
  have hset : (fun z i => z i - b i) ⁻¹' chamber σ 0 ∩ (Set.univ.pi fun i => Ioi (b i)) =
      chamber σ a := by
    ext z
    constructor
    · rintro ⟨hz, _⟩ i
      have h := hz i
      simpa only [he, Pi.zero_apply, sub_pos] using h
    · intro hz
      have hpos : ∀ i, 0 < consecutiveGap ((fun j => z j - b j) ∘ σ) i := fun i => by
        rw [he, sub_pos]
        exact hz i
      refine ⟨hpos, Set.mem_univ_pi.mpr (fun i => ?_)⟩
      simpa [Function.comp_def] using sub_pos.mp (((gaps_pos _).1 hpos).1 (σ.symm i))
  have H := congrArg (fun M : Measure (Fin n → ℝ) => M (chamber σ 0)) (joint_residual_shift b hb)
  rw [Measure.map_apply (by fun_prop) (measurable_chamber σ 0),
    Measure.restrict_apply ((by fun_prop : Measurable (fun (z : Fin n → ℝ) i => z i - b i))
      (measurable_chamber σ 0)), hset, smul_apply, smul_eq_mul] at H
  rw [H, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]
  congr 3
  exact congrArg Neg.neg ((Equiv.sum_comp σ.symm (prefixSum a)).trans (sum_prefix a))

private lemma good_thresholds (n : ℕ) :
    ∀ᵐ z ∂thresholdLaw n, (∀ i, 0 < z i) ∧ Function.Injective z := by
  have hp (i : Fin n) : ∀ᵐ z ∂thresholdLaw n, 0 < z i := by
    apply ae_iff.mpr
    simp only [not_lt]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    simpa using exp_threshold_cdf n i (u := 0) le_rfl
  have hI : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) => z i) (thresholdLaw n) :=
    iIndepFun_pi (μ := fun _ => expMeasure 1) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hν (i : Fin n) : (thresholdLaw n).map (Function.eval i) = expMeasure 1 :=
    (measurePreserving_eval (fun _ : Fin n => expMeasure 1) i).map_eq
  have hne (i j : Fin n) (hij : i ≠ j) : ∀ᵐ z ∂thresholdLaw n, z i ≠ z j := by
    let := (by unfold expMeasure gammaMeasure; infer_instance : NullSingletonClass (expMeasure 1))
    let f (z : Fin n → ℝ) := (z i, z j)
    have hd : MeasurableSet {v : ℝ × ℝ | v.1 ≠ v.2} := (measurableSet_eq_fun
      measurable_fst measurable_snd).compl
    have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp (hI.indepFun hij)
    change (thresholdLaw n).map f = ((thresholdLaw n).map (Function.eval i)).prod
      ((thresholdLaw n).map (Function.eval j)) at h
    rw [hν i, hν j] at h
    apply (ae_map_iff (by dsimp [f]; fun_prop : AEMeasurable f (thresholdLaw n)) hd).mp
    rw [h, Measure.ae_prod_iff_ae_ae hd]
    exact ae_of_all _ fun x => ((expMeasure 1).ae_ne x).mono fun _ he => he.symm
  have hij (i j : Fin n) : ∀ᵐ z ∂thresholdLaw n, z i = z j → i = j := by
    by_cases h : i = j
    · exact ae_of_all _ fun _ _ => h
    · exact (hne i j h).mono fun _ hne he => (hne he).elim
  filter_upwards [ae_all_iff.2 hp, ae_all_iff.2 (fun i => ae_all_iff.2 (hij i))] with z h0 h
  exact ⟨h0, fun {i j} => h i j⟩

private lemma chamber_union {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    {z | ∀ i, a i < consecutiveGap (orderStatistic z) i} = ⋃ σ, chamber σ a := by
  ext z
  constructor
  · exact fun h => Set.mem_iUnion.mpr ⟨Tuple.sort z, h⟩
  · intro h
    obtain ⟨σ, hs⟩ := Set.mem_iUnion.mp h
    rw [chamber_sort ha hs] at hs
    exact hs

private lemma chamber_disjoint {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Pairwise (Function.onFun Disjoint (fun σ : Equiv.Perm (Fin n) => chamber σ a)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hz hw =>
    h ((chamber_sort ha hz).trans (chamber_sort ha hw).symm)

private lemma good_gaps (n : ℕ) :
    ∀ᵐ z ∂thresholdLaw n, ∀ i, 0 < consecutiveGap (orderStatistic z) i := by
  filter_upwards [good_thresholds n] with z hz
  exact (gaps_pos _).2 ⟨fun i => hz.1 _, (Tuple.monotone_sort z).strictMono_of_injective
    (hz.2.comp (Tuple.sort z).injective)⟩

private lemma spacing_orthant {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    thresholdLaw n {z | ∀ i, a i < consecutiveGap (orderStatistic z) i} =
      ENNReal.ofReal (exp (-(∑ i, ((n - i.val : ℕ) : ℝ) * a i))) := by
  have h0 : thresholdLaw n (⋃ σ : Equiv.Perm (Fin n), chamber σ 0) = 1 := by
    rw [← chamber_union 0 (fun _ => le_rfl)]
    have hm : MeasurableSet (⋃ σ : Equiv.Perm (Fin n), chamber σ 0) :=
      MeasurableSet.iUnion fun σ => measurable_chamber σ 0
    rw [← chamber_union 0 (fun _ => le_rfl)] at hm
    exact (prob_compl_eq_zero_iff hm).mp (ae_iff.mp (good_gaps n))
  rw [chamber_union a ha, measure_iUnion (chamber_disjoint a ha)
    (fun σ => measurable_chamber σ a), tsum_fintype]
  simp_rw [chamber_mass _ a ha]
  rw [measure_iUnion (chamber_disjoint 0 (fun _ => le_rfl)) (fun σ => measurable_chamber σ 0),
    tsum_fintype] at h0
  rw [← Finset.mul_sum, h0, mul_one]

private def spanning_tails (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.FiniteSpanningSetsIn (Set.range Ioi) where
  set k := Ioi (-(k : ℝ))
  set_mem k := ⟨_, rfl⟩
  finite _ := measure_lt_top _ _
  spanning := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    exact Set.mem_iUnion.mpr ⟨k, by change -(k : ℝ) < x; linarith⟩

/-- Rényi's representation: the spacings of the *actual sorted lineage thresholds*, with the
first measured from zero, have the joint product law of exponentials of rates `n,n−1,…,1`.
Thresholds: `n` independent unit exponentials; the empty product is included.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§2.3, 3.1.2–3.1.3; the joint
order-statistic identification is derived here by translating each ordering chamber. -/
theorem exponential_order_spacings (n : ℕ) :
    HasLaw (fun z : Fin n → ℝ => consecutiveGap (orderStatistic z))
      (Measure.pi (fun i : Fin n => expMeasure ((n - i.val : ℕ) : ℝ))) (thresholdLaw n) := by
  let rates (i : Fin n) : ℝ := (n - i.val : ℕ)
  have hr (i : Fin n) : 0 < rates i := Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)
  have (i : Fin n) : IsProbabilityMeasure (expMeasure (rates i)) :=
    isProbabilityMeasure_expMeasure (hr i)
  have hm : Measurable (fun z : Fin n → ℝ => consecutiveGap (orderStatistic z)) := by
    apply Measurable.of_eval
    intro i
    unfold consecutiveGap
    split_ifs
    · simpa only [sub_zero] using measurable_orderStatistic i
    · exact (measurable_orderStatistic i).sub (measurable_orderStatistic _)
  refine ⟨hm.aemeasurable, Eq.symm ?_⟩
  apply Measure.pi_eq_generateFrom (μ := fun i => expMeasure (rates i))
    (C := fun _ => Set.range Ioi) (fun _ => (borel_eq_generateFrom_Ioi (α := ℝ)).symm)
    (fun _ => isPiSystem_Ioi) (fun i => spanning_tails _)
  intro s hs
  choose a ha using hs
  have hS : s = fun i => Ioi (a i) := funext fun i => (ha i).symm
  rw [hS]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
  have he : (fun z : Fin n → ℝ => consecutiveGap (orderStatistic z)) ⁻¹'
      (Set.univ.pi fun i => Ioi (a i))
      =ᵐ[thresholdLaw n] {z | ∀ i, max 0 (a i) < consecutiveGap (orderStatistic z) i} := by
    filter_upwards [good_gaps n] with z hz
    simp [max_lt_iff, hz]
  rw [measure_congr he, spacing_orthant _ (fun _ => le_max_left _ _)]
  have hfactor (i : Fin n) : expMeasure (rates i) (Ioi (a i)) =
      ENNReal.ofReal (exp (-(rates i * max 0 (a i)))) := by
    rw [← exp_tail (hr i), ofReal_measureReal]
  simp_rw [hfactor]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

/-- Joint law of the actual hitting times of the reconstructed count. For every `k < n`, take
the infimum of nonnegative times at which at least `k+1` lineages have died. The whole vector
has the law of `h` applied to the prefix sums of independent `Exp(n),…,Exp(1)` draws.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Threshold law: `n` independent unit exponentials.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.2, Algorithm 1. -/
theorem reconstructed_hitting_times_law (p : Parameters) (n : ℕ) :
    HasLaw (fun (z : Fin n → ℝ) (k : Fin n) =>
      sInf {t : ℝ | 0 ≤ t ∧ k.val + 1 ≤ n - reconstructed p z t})
      ((Measure.pi (fun i : Fin n => expMeasure ((n - i.val : ℕ) : ℝ))).map
        (fun (w : Fin n → ℝ) k => p.inverseClock (∑ j ∈ Finset.Iic k, w j))) (thresholdLaw n) := by
  have hm : Measurable (fun (w : Fin n → ℝ) k => p.inverseClock (prefixSum w k)) := by
    apply Measurable.of_eval
    intro k
    unfold Parameters.inverseClock prefixSum
    fun_prop
  apply ((hasLaw_map hm.aemeasurable).comp (exponential_order_spacings n)).congr
  filter_upwards [good_thresholds n] with z hz
  funext k
  rw [(event_time_isLeast p z (fun i => (hz.1 i).le) k).csInf_eq]
  have inv : prefixSum (consecutiveGap (orderStatistic z)) = orderStatistic z :=
    gap_eq_iff.mp (funext fun i => gap_prefix _ i)
  change p.inverseClock (orderStatistic z k) =
    p.inverseClock (prefixSum (consecutiveGap (orderStatistic z)) k)
  rw [inv]

/-! ### Exchangeability of pendant edges -/

/-- Split a ranked history on `n+2` lineages into its first unordered merger and the ranked
history on the remaining `n+1` lineages, shifting the chronological coordinate by one.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Algorithm 1. -/
def splitHistory (n : ℕ) :
    RankedHistory (n + 2) ≃ LineagePair (n + 2) × RankedHistory (n + 1) :=
  ((Fin.consEquiv (fun i : Fin (n + 1) => LineagePair (n + 2 - (i : ℕ)))).symm).trans
    (Equiv.prodCongr (Equiv.cast (by simp)) (Equiv.piCongrRight fun i => Equiv.cast (by
      congr 1
      change n + 2 - (i.val + 1) = n + 1 - i.val
      omega)))

/-- Relabel an unordered merger pair by applying `ρ` to its two elements.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Algorithm 1. -/
def permutePair {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (LineagePair n) :=
  ρ.finsetCongr.subtypeEquiv (fun s => by simp)

/-- Induced permutation after merging the two partners of `s`. In both labelings delete the
larger of the two labels and retain the smaller as representative of the new lineage. If `ρ`
reverses the partners' relative order, interchange their images before deleting the larger.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Algorithm 1; derived here using
the smaller-label convention for ranked histories. -/
def permAfterMerger {n : ℕ} (ρ : Equiv.Perm (Fin (n + 1))) (s : LineagePair (n + 1)) :
    Equiv.Perm (Fin n) := by
  let larger (v : LineagePair (n + 1)) :=
    v.val.max' (Finset.card_pos.mp (by rw [v.property]; decide))
  let a := larger s
  let b := larger (permutePair ρ s)
  let f := ρ.trans (Equiv.swap (ρ a) b)
  have hab : f a = b := by simp [f]
  let e : {x : Fin (n + 1) // x ≠ a} ≃ {y : Fin (n + 1) // y ≠ b} :=
    f.subtypeEquiv (fun x => by rw [← hab, f.injective.ne_iff])
  exact (finSuccAboveEquiv a).trans (e.trans (finSuccAboveEquiv b).symm)

/-- Relabel every pair in a ranked merger history by a permutation of the initial tips. After
mapping the first pair, keep the smaller partner as the representative in each labeling, delete
the larger partner, and transport all subsequent choices by the resulting permutation on the
remaining ranks. With fewer than two tips the history is empty.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.2, Algorithm 1; relabeling
is derived here using the smaller-index convention for ranked histories. -/
noncomputable def relabelHistory : (n : ℕ) → Equiv.Perm (Fin n) → Equiv.Perm (RankedHistory n)
  | 0, _ => Equiv.refl _
  | 1, _ => Equiv.refl _
  | n + 2, ρ => (splitHistory n).trans ((Equiv.prodShear (permutePair ρ) fun s =>
      relabelHistory (n + 1) (permAfterMerger ρ s)).trans (splitHistory n).symm)

/-- Every permutation of the initial `n` tip labels preserves the law of the entire ranked
random-joining history, including subsequent pair choices after the surviving ranks change.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.2, Algorithm 1; derived here
from equal masses of ranked histories. -/
theorem relabelHistory_preserves (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    MeasurePreserving (relabelHistory n ρ) (randomJoining n) (randomJoining n) := by
  let e := relabelHistory n ρ
  have hm : Measurable e := Measurable.of_discrete
  refine ⟨hm, Measure.ext_of_singleton fun h => ?_⟩
  change ((randomJoining n).map e) {h} = randomJoining n {h}
  have hs : e ⁻¹' ({h} : Set _) = {e.symm h} := by
    ext x
    exact e.apply_eq_iff_eq_symm_apply
  rw [Measure.map_apply hm (measurableSet_singleton _), hs]
  simp only [MathlibExt.Biology.PopulationGenetics.Coalescent.randomJoining_singleton]

/-- The pendant CDF of a specified tip: interchange its label with zero in the actual merger
history, then test whether zero is unmerged at the reconstructed count. The independent lineage
count does not depend on these tip labels.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Tag: `i` is one of the `n+1` initial tips; an ordinary pendant edge requires at least two tips.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.2.2, Proposition 3.1. -/
noncomputable def taggedPendantCDF (p : Parameters) {n : ℕ} (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  1 - ((thresholdLaw (n + 1)).prod (randomJoining (n + 1))).real
    {w | relabelHistory (n + 1) (Equiv.swap i 0) w.2 ∈
      unmergedHistories (n + 1) (reconstructed p w.1 t)}

/-- Every specified tip has the same pendant CDF as tip zero, for all `n+1` initial tips,
as an equality of functions of time (the probability interpretation is for `t ≥ 0`).
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Tag: any `i : Fin (n+1)`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.2.2, Proposition 3.1; the
exchangeability step is derived here from random joining. -/
theorem taggedPendantCDF_eq (p : Parameters) {n : ℕ} (i : Fin (n + 1)) :
    taggedPendantCDF p i = pendantCDF p (n + 1) := by
  funext t
  let e := relabelHistory (n + 1) (Equiv.swap i 0)
  have he := relabelHistory_preserves (n + 1) (Equiv.swap i 0)
  let A : Set ((Fin (n + 1) → ℝ) × RankedHistory (n + 1)) :=
    {w | w.2 ∈ unmergedHistories (n + 1) (reconstructed p w.1 t)}
  have hA : MeasurableSet A :=
    (((measurable_survivors (n + 1) (∫ x in (0 : ℝ)..t, p.rate x)).comp measurable_fst).prodMk
      measurable_snd) (Set.to_countable {a : ℕ × RankedHistory (n + 1) |
        a.2 ∈ unmergedHistories (n + 1) a.1}).measurableSet
  have hM : MeasurePreserving (Prod.map (id : (Fin (n + 1) → ℝ) → _) e)
      ((thresholdLaw (n + 1)).prod (randomJoining (n + 1)))
      ((thresholdLaw (n + 1)).prod (randomJoining (n + 1))) :=
    (MeasurePreserving.id _).prod he
  exact congrArg (fun m : ENNReal => 1 - m.toReal) (hM.measure_preimage hA.nullMeasurableSet)

/-- In a sample of `n+2` tips, the CDF averaged over a uniformly chosen tip has the pendant
edge density of Proposition 3.1, `2ψλ(λ−μ)³ exp((λ−μ)t) / (ψλ exp((λ−μ)t)−μ+λ(1−ψ))³`.
Rates: `0 ≤ μ < λ`.
Sampling: `0 < ψ ≤ 1`.
Time: `t ≥ 0`.
Tip law: uniform on the initial tips, independently of the sampled tree.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Proposition 3.1. -/
theorem uniform_pendant_density (p : Parameters) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (∑ i : Fin (n + 2), taggedPendantCDF p i s) / (n + 2 : ℕ))
      (2 * p.sampledBirth * p.growth ^ 3 * exp (p.growth * t) /
        (p.sampledBirth * exp (p.growth * t) - (p.death - p.birth * (1 - p.sampling))) ^ 3)
      (Ici 0) t := by
  simp_rw [taggedPendantCDF_eq p]
  have h : (n : ℝ) + 2 ≠ 0 := by positivity
  simpa [nsmul_eq_mul, Nat.cast_add, mul_div_cancel_left₀ _ h] using
    (pendant_density p (n := n + 2) (by omega) ht)

end Phylogenetics.Reconstructed

end
