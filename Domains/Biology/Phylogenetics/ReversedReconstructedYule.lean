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

open Real Set MeasureTheory ProbabilityTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent (RankedHistory randomJoining)

namespace Phylogenetics.Reconstructed

/-- Parameters of a supercritical linear birth–death process with independent present-day sampling.
The death and birth rates satisfy `0 ≤ μ < λ`; the sampling probability satisfies `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§1.2 and 3. -/
structure Parameters where
  birth : ℝ
  death : ℝ
  sampling : Set.Ioc (0 : ℝ) 1
  death_nonneg : 0 ≤ death
  supercritical : death < birth

namespace Parameters

private abbrev r (p : Parameters) := p.birth - p.death
private abbrev a (p : Parameters) := (p.sampling : ℝ) * p.birth
private theorem hr (p : Parameters) : 0 < p.r := sub_pos.mpr p.supercritical
private theorem ha (p : Parameters) : 0 < p.a :=
  mul_pos p.sampling.property.1 (p.death_nonneg.trans_lt p.supercritical)

private noncomputable def denom (p : Parameters) (t : ℝ) : ℝ :=
  1 + p.a / p.r * (exp (p.r * t) - 1)

private theorem one_le_denom (p : Parameters) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ p.denom t := by
  exact le_add_of_nonneg_right (mul_nonneg (div_pos p.ha p.hr).le
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg p.hr.le ht))))

private theorem denom_pos (p : Parameters) {t : ℝ} (ht : 0 ≤ t) : 0 < p.denom t :=
  zero_lt_one.trans_le (p.one_le_denom ht)

/-- The per-lineage death rate `ψλ exp((λ−μ)t) / (1 + ψλ/(λ−μ) (exp((λ−μ)t)−1))`.
For `0 ≤ μ < λ`, `0 < ψ ≤ 1`, this models the sample genealogy at backward times `t ≥ 0`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (1.7). -/
noncomputable def rate (p : Parameters) (t : ℝ) : ℝ := p.a * exp (p.r * t) / p.denom t

/-- The Yule clock `g(t) = log(1 + ψλ/(λ−μ) (exp((λ−μ)t)−1))`.
For `0 ≤ μ < λ`, `0 < ψ ≤ 1`, this converts nonnegative backward time to unit-rate time.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eqs. (3.1), (3.4). -/
noncomputable def clock (p : Parameters) (t : ℝ) : ℝ := log (p.denom t)

/-- The inverse clock `h(u) = log(1 + (λ−μ)/(ψλ) (exp(u)−1)) / (λ−μ)`.
For `0 ≤ μ < λ`, `0 < ψ ≤ 1`, the inverse is used at `u ≥ 0`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.4). -/
noncomputable def inverseClock (p : Parameters) (u : ℝ) : ℝ :=
  log (1 + p.r / p.a * (exp u - 1)) / p.r

private theorem clock_nonneg (p : Parameters) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ p.clock t :=
  log_nonneg (p.one_le_denom ht)

private theorem inverse_arg (p : Parameters) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ 1 + p.r / p.a * (exp u - 1) :=
  le_add_of_nonneg_right (mul_nonneg (div_pos p.hr p.ha).le (sub_nonneg.mpr (one_le_exp hu)))

private theorem inverse_nonneg (p : Parameters) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ p.inverseClock u :=
  div_nonneg (log_nonneg (p.inverse_arg hu)) p.hr.le

private theorem clock_strictMono (p : Parameters) : StrictMonoOn p.clock (Ici 0) := by
  intro s hs t _ hst
  exact log_lt_log (p.denom_pos hs) (add_lt_add_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right (exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hst p.hr)) 1) (div_pos p.ha p.hr)) 1)

/-- For `0 ≤ μ < λ`, `0 < ψ ≤ 1`, the two explicit clocks are mutual inverses on `[0,∞)`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.4). -/
theorem clock_inverses (p : Parameters) :
    (∀ t, 0 ≤ t → p.inverseClock (p.clock t) = t) ∧
    (∀ u, 0 ≤ u → p.clock (p.inverseClock u) = u) := by
  constructor
  · intro t ht
    rw [inverseClock, clock, exp_log (p.denom_pos ht)]
    have h : 1 + p.r / p.a * (p.denom t - 1) = exp (p.r * t) := by
      unfold denom
      field_simp [p.hr.ne', p.ha.ne'] <;> ring
    rw [h, log_exp, mul_div_cancel_left₀ _ p.hr.ne']
  · intro u hu
    unfold clock denom inverseClock
    rw [mul_div_cancel₀ _ p.hr.ne', exp_log (zero_lt_one.trans_le (p.inverse_arg hu))]
    calc
      _ = log (exp u) := by congr 1; field_simp [p.hr.ne', p.ha.ne'] <;> ring
      _ = u := log_exp u

/-- At any `t ≥ 0`, for `0 ≤ μ < λ` and `0 < ψ ≤ 1`, the derivative of the explicit clock is
exactly the reconstructed per-lineage rate.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eqs. (1.7), (3.1). -/
theorem hasDerivAt_clock (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt p.clock (p.rate t) t := by
  have hd := (((((hasDerivAt_id' t).const_mul p.r).exp.sub_const 1).const_mul
    (p.a / p.r)).const_add 1).log (p.denom_pos ht).ne'
  apply hd.congr_deriv
  unfold rate denom
  field_simp [p.hr.ne'] <;> ring

/-- On every interval `0 ≤ s ≤ t`, for `0 ≤ μ < λ`, `0 < ψ ≤ 1`, integrating the reconstructed
per-lineage rate gives `g(t) − g(s)`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.1). -/
theorem integral_rate (p : Parameters) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x in s..t, p.rate x = p.clock t - p.clock s := by
  have hc : ContinuousOn p.rate (Icc s t) := by
    unfold rate
    exact (by fun_prop : Continuous (fun x : ℝ => p.a * exp (p.r * x))).continuousOn.div
      (by unfold denom; fun_prop) (fun _ hx => (p.denom_pos (hs.trans hx.1)).ne')
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable_of_Icc hst)
  rw [uIcc_of_le hst]
  exact fun x hx => p.hasDerivAt_clock (hs.trans hx.1)

private theorem clock_zero (p : Parameters) : p.clock 0 = 0 := by simp [clock, denom]

/-- For `0 ≤ μ < λ`, `0 < ψ ≤ 1`, `t ≥ 0`, per-lineage survival from the present is
`exp(−∫₀ᵗ m) = 1 / (1 + ψλ/(λ−μ) (exp((λ−μ)t)−1))`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.1.1, following Eq. (3.1). -/
theorem lineage_survival (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    exp (-(∫ x in (0 : ℝ)..t, p.rate x)) =
      1 / (1 + p.a / p.r * (exp (p.r * t) - 1)) := by
  rw [p.integral_rate le_rfl ht, p.clock_zero, sub_zero, clock, exp_neg,
    exp_log (p.denom_pos ht), one_div]
  rfl

/-- The complete-sampling parameters have the same `0 ≤ μ < λ` and sampling probability `1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §3.2.1. -/
def complete (p : Parameters) : Parameters := {p with sampling := ⟨1, zero_lt_one, le_rfl⟩}

/-- The complete-sampling time corresponding to backward time `t` is
`log(1 + ψ (exp((λ−μ)t)−1)) / (λ−μ)` for `0 ≤ μ < λ`, `0 < ψ ≤ 1`, and `t ≥ 0`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eq. (3.7). -/
noncomputable def samplingClock (p : Parameters) (t : ℝ) : ℝ :=
  log (1 + (p.sampling : ℝ) * (exp (p.r * t) - 1)) / p.r

private theorem sampling_arg (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ 1 + (p.sampling : ℝ) * (exp (p.r * t) - 1) :=
  le_add_of_nonneg_right (mul_nonneg p.sampling.property.1.le
    (sub_nonneg.mpr (one_le_exp (mul_nonneg p.hr.le ht))))

private theorem sampling_nonneg (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ p.samplingClock t := div_nonneg (log_nonneg (p.sampling_arg ht)) p.hr.le

private theorem clock_complete (p : Parameters) {t : ℝ} (ht : 0 ≤ t) :
    p.complete.clock (p.samplingClock t) = p.clock t := by
  unfold clock denom samplingClock
  change log (1 + (1 * p.birth) / p.r * (exp (p.r * (_ / p.r)) - 1)) = _
  rw [mul_div_cancel₀ _ p.hr.ne', exp_log (zero_lt_one.trans_le (p.sampling_arg ht))]
  congr 1
  dsimp only [a]
  ring

end Parameters

/-- Count the surviving lineages with thresholds `z₁,…,zₙ`: precisely those with `zᵢ > u`.
The thresholds are independent unit exponentials for the time-reversed rate-one Yule process.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§2.1, 2.3. -/
noncomputable def survivors {n : ℕ} (z : Fin n → ℝ) (u : ℝ) : ℕ :=
  {i | u < z i}.ncard

/-- Construct the reversed reconstructed count at backward time `t ≥ 0` by killing lineage `i`
when its unit exponential threshold `zᵢ` is reached by the integral of its per-lineage rate.
The sample size is `n`, with `0 ≤ μ < λ` and `0 < ψ ≤ 1`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, §§1.2, 2.1, 3.1.3. -/
noncomputable def reconstructed {n : ℕ} (p : Parameters) (z : Fin n → ℝ) (t : ℝ) : ℕ :=
  survivors z (∫ x in (0 : ℝ)..t, p.rate x)

/-- Both time changes of the reversed reconstructed process hold simultaneously, path by path
under shared thresholds: `Xψ(t) = Y(g(t))`, `Xψ(h(t)) = Y(t)`, and `Xψ(t) = X₁(g₂(t))`.
For every sample size, `0 ≤ μ < λ`, `0 < ψ ≤ 1`, every threshold vector, and `t ≥ 0`.
Sources: Ignatieva, Hein and Jenkins, arXiv:1912.04861v2, Eqs. (3.4), (3.7). -/
theorem time_rescaling {n : ℕ} (p : Parameters) (z : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    reconstructed p z t = survivors z (p.clock t) ∧
    reconstructed p z (p.inverseClock t) = survivors z t ∧
    reconstructed p z t = reconstructed p.complete z (p.samplingClock t) := by
  simp only [reconstructed, p.integral_rate le_rfl ht,
    p.integral_rate le_rfl (p.inverse_nonneg ht),
    p.complete.integral_rate le_rfl (p.sampling_nonneg ht), Parameters.clock_zero, sub_zero,
    p.clock_inverses.2 t ht, p.clock_complete ht, and_self]

end Phylogenetics.Reconstructed
