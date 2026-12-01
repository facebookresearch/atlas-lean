/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability

/-!
# Clonal growth rates from serial cancer cell fractions

A cancer cell fraction measures a *share*, not an absolute population. Multiply it by the
circulating tumor-cell count per unit volume and by the volume in the same units. Fractions
are inputs to this model: they may, for example, come from a copy-number- and purity-corrected
estimate. Biologically they lie in `[0, 1]`; log fits require positive sizes, but none of the
cancellation identities needs the upper bound on the fraction.

With a constant net growth rate, log size is affine in sampling time. The two-point estimator
and ordinary least squares therefore recover the rate exactly for noiseless observations. A
common volume changes only the log intercept; even a time-varying common count per unit volume
cancels when comparing two clones at the same visits. These are deterministic identities for
given fractions, not uncertainty or coverage claims about a fitted patient trajectory.

## Reference

J. A. Burger, D. A. Landau, A. Taylor-Weiner et al., *Clonal evolution in patients with chronic
lymphocytic leukaemia developing resistance to BTK inhibition*, Nature Communications **7**, 11589
(2016), Methods, “ABSOLUTE analysis and clonal evolution mapping” and “Mathematical analysis of
clonal kinetics”. <https://doi.org/10.1038/ncomms11589>.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.ClonalGrowthRate

/-- Absolute number of circulating cells of a clone, estimated from its cancer cell fraction,
the circulating tumor-cell count per unit volume, and the total volume. -/
noncomputable def cloneSize (fraction countPerVolume volume : ℝ) : ℝ :=
  fraction * countPerVolume * volume

/-- Positive measurements give a size in the domain of the biological log model. -/
theorem cloneSize_pos {c A V : ℝ} (hc : 0 < c) (hA : 0 < A) (hV : 0 < V) :
    0 < cloneSize c A V := mul_pos (mul_pos hc hA) hV

/-- Constant net growth (or decline) at rate `r`, starting with `n₀` cells at time zero. -/
noncomputable def exponentialSize (n₀ r t : ℝ) : ℝ := n₀ * Real.exp (r * t)

/-- A positive exponential trajectory is affine on the log scale. -/
theorem log_exponentialSize {n₀ : ℝ} (h₀ : 0 < n₀) (r t : ℝ) :
    Real.log (exponentialSize n₀ r t) = Real.log n₀ + r * t := by
  rw [exponentialSize, Real.log_mul h₀.ne' (Real.exp_pos _).ne', Real.log_exp]

open MathlibExt.Probability.FiniteProbability

/-- Secant slope of the log sizes; a growth estimate only for positive sizes and distinct visits.
Equal times give zero by the field convention, not an identified zero growth rate. -/
noncomputable def twoPointRate (t₁ t₂ n₁ n₂ : ℝ) : ℝ :=
  (Real.log n₂ - Real.log n₁) / (t₂ - t₁)

/-- Noiseless exponential observations at two successive visits identify the net rate. -/
theorem twoPointRate_exponentialSize {n₀ t₁ t₂ : ℝ} (h₀ : 0 < n₀) (ht : t₁ < t₂) (r : ℝ) :
    twoPointRate t₁ t₂ (exponentialSize n₀ r t₁) (exponentialSize n₀ r t₂) = r := by
  rw [twoPointRate, log_exponentialSize h₀, log_exponentialSize h₀,
    div_eq_iff (sub_pos.mpr ht).ne']
  ring

/-- A positive two-point rate means the absolute clone size increased. -/
theorem twoPointRate_pos_iff {t₁ t₂ n₁ n₂ : ℝ} (ht : t₁ < t₂) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    0 < twoPointRate t₁ t₂ n₁ n₂ ↔ n₁ < n₂ := by
  rw [twoPointRate, div_pos_iff_of_pos_right (sub_pos.mpr ht), sub_pos, Real.log_lt_log_iff h₁ h₂]

/-- A negative two-point rate means the absolute clone size declined. -/
theorem twoPointRate_neg_iff {t₁ t₂ n₁ n₂ : ℝ} (ht : t₁ < t₂) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    twoPointRate t₁ t₂ n₁ n₂ < 0 ↔ n₂ < n₁ := by
  rw [twoPointRate, div_lt_iff₀ (sub_pos.mpr ht), zero_mul, sub_neg, Real.log_lt_log_iff h₂ h₁]

/-- Equal absolute sizes, and only those, give a zero rate between successive visits. -/
theorem twoPointRate_eq_zero_iff {t₁ t₂ n₁ n₂ : ℝ} (ht : t₁ < t₂) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    twoPointRate t₁ t₂ n₁ n₂ = 0 ↔ n₂ = n₁ := by
  simp [twoPointRate, div_eq_zero_iff, (sub_pos.mpr ht).ne', sub_eq_zero,
    Real.log_injOn_pos.eq_iff h₂ h₁]

/-- A constant positive volume cancels from the two log sizes, even with changing cell counts. -/
theorem twoPointRate_volume_invariant {c₁ c₂ A₁ A₂ V : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hV : 0 < V) (t₁ t₂ : ℝ) :
    twoPointRate t₁ t₂ (cloneSize c₁ A₁ V) (cloneSize c₂ A₂ V) =
      twoPointRate t₁ t₂ (c₁ * A₁) (c₂ * A₂) := by
  rw [twoPointRate, twoPointRate, cloneSize, cloneSize,
    Real.log_mul (mul_pos hc₂ hA₂).ne' hV.ne', Real.log_mul (mul_pos hc₁ hA₁).ne' hV.ne']
  ring

/-- The growth-rate difference of two clones in the same two samples is the secant slope of
log fraction ratios: neither the common volume nor either visit's total cell count is needed. -/
theorem twoPointRate_sub_eq_fractionRatio {c₁ c₂ d₁ d₂ A₁ A₂ V : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hV : 0 < V) (t₁ t₂ : ℝ) :
    twoPointRate t₁ t₂ (cloneSize c₁ A₁ V) (cloneSize c₂ A₂ V) -
      twoPointRate t₁ t₂ (cloneSize d₁ A₁ V) (cloneSize d₂ A₂ V) =
      twoPointRate t₁ t₂ (c₁ / d₁) (c₂ / d₂) := by
  rw [twoPointRate_volume_invariant hc₁ hc₂ hA₁ hA₂ hV,
    twoPointRate_volume_invariant hd₁ hd₂ hA₁ hA₂ hV]
  simp only [twoPointRate, Real.log_mul hc₁.ne' hA₁.ne', Real.log_mul hc₂.ne' hA₂.ne',
    Real.log_mul hd₁.ne' hA₁.ne', Real.log_mul hd₂.ne' hA₂.ne', Real.log_div hc₁.ne' hd₁.ne',
    Real.log_div hc₂.ne' hd₂.ne']
  ring

/-- Ordinary least-squares slope of the *log sizes* against the visit times. A unique fitted
rate requires at least two different times; the fit need not be noiseless. -/
noncomputable def logLinearRate {m : ℕ} (t n : Fin m → ℝ) : ℝ :=
  olsSlope t fun i => Real.log (n i)

private theorem timeSpread_ne_zero {m : ℕ} {t : Fin m → ℝ} (ht : ∃ i j, t i ≠ t j) :
    sxy t t ≠ 0 := by
  obtain ⟨i, j, hij⟩ := ht
  intro h
  exact hij ((sub_eq_zero.mp (sub_sampleMean_eq_zero_of_sxy_self_eq_zero h i)).trans
    (sub_eq_zero.mp (sub_sampleMean_eq_zero_of_sxy_self_eq_zero h j)).symm)

/-- A noiseless exponential fit at two or more distinct visit times recovers the true rate. -/
theorem logLinearRate_exponentialSize {m : ℕ} {t : Fin m → ℝ} (ht : ∃ i j, t i ≠ t j)
    {n₀ : ℝ} (h₀ : 0 < n₀) (r : ℝ) :
    logLinearRate t (fun i => exponentialSize n₀ r (t i)) = r := by
  simpa only [logLinearRate, log_exponentialSize h₀] using
    olsSlope_affine (timeSpread_ne_zero ht) (Real.log n₀) r

/-- The exponential of the fitted log intercept recovers size at treatment start under the
noiseless model, even if no sample was taken there. -/
theorem exp_olsIntercept_exponentialSize {m : ℕ} {t : Fin m → ℝ} (ht : ∃ i j, t i ≠ t j)
    {n₀ : ℝ} (h₀ : 0 < n₀) (r : ℝ) :
    Real.exp (olsIntercept t (fun i => Real.log (exponentialSize n₀ r (t i)))) = n₀ := by
  simp only [log_exponentialSize h₀, olsIntercept_affine (timeSpread_ne_zero ht), Real.exp_log h₀]

/-- A common positive volume has no effect on the fitted rate for any series of positive sizes.
Adding its logarithm to every response leaves the centered cross product unchanged. -/
theorem logLinearRate_volume_invariant {m : ℕ} (t : Fin m → ℝ) {c A : Fin m → ℝ}
    (hc : ∀ i, 0 < c i) (hA : ∀ i, 0 < A i) {V : ℝ} (hV : 0 < V) :
    logLinearRate t (fun i => cloneSize (c i) (A i) V) =
      logLinearRate t (fun i => c i * A i) := by
  simp only [logLinearRate, cloneSize, Real.log_mul (mul_pos (hc _) (hA _)).ne' hV.ne', olsSlope]
  congr 1
  simp only [sxy_eq_sum_sub_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_sub_sampleMean, zero_mul, add_zero]

private theorem sxy_pair (x y : Fin 2 → ℝ) :
    sxy x y = (x 1 - x 0) * (y 1 - y 0) / 2 := by
  simp only [sxy_eq_sum_sub_mul, sampleMean_eq_sum_div, Fin.sum_univ_two, Fintype.card_fin,
    Nat.cast_ofNat]
  ring

/-- On two successive visits, OLS on log sizes is exactly the two-point estimator. -/
theorem logLinearRate_pair (t n : Fin 2 → ℝ) (ht : t 0 < t 1) :
    logLinearRate t n = twoPointRate (t 0) (t 1) (n 0) (n 1) := by
  rw [logLinearRate, olsSlope, sxy_pair, sxy_pair, twoPointRate]
  field_simp [(sub_pos.mpr ht).ne']

/-- For matched visits, the difference of fitted rates equals the fitted rate of the fraction
ratio, even with noisy observations and a different total cell count at every visit. -/
theorem logLinearRate_sub_eq_fractionRatio {m : ℕ} (t : Fin m → ℝ) {c d A : Fin m → ℝ}
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (hA : ∀ i, 0 < A i) {V : ℝ} (hV : 0 < V) :
    logLinearRate t (fun i => cloneSize (c i) (A i) V) -
      logLinearRate t (fun i => cloneSize (d i) (A i) V) =
      logLinearRate t (fun i => c i / d i) := by
  rw [logLinearRate_volume_invariant t hc hA hV, logLinearRate_volume_invariant t hd hA hV]
  simp only [logLinearRate, olsSlope, ← sub_div]
  congr 1
  simp only [sxy_eq_sum_sub_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_mul (hc i).ne' (hA i).ne', Real.log_mul (hd i).ne' (hA i).ne',
    Real.log_div (hc i).ne' (hd i).ne']
  ring

/-- Initial size obtained by carrying an observed size back to time zero at the fitted rate. -/
noncomputable def backExtrapolatedSize (n r t : ℝ) : ℝ := n * Real.exp (-(r * t))

/-- Back-extrapolation exactly reverses a constant exponential trajectory. -/
theorem backExtrapolatedSize_exponentialSize (n₀ r t : ℝ) :
    backExtrapolatedSize (exponentialSize n₀ r t) r t = n₀ := by
  rw [backExtrapolatedSize, exponentialSize, mul_assoc, ← Real.exp_add]
  simp

/-- Time to change size by a factor of two: to double for positive `r`, to halve for negative
`r`. At zero rate there is no such time; the totalized quotient then has no kinetic meaning. -/
noncomputable def factorTwoTime (r : ℝ) : ℝ := Real.log 2 / |r|

/-- An expanding clone doubles over one factor-two time. -/
theorem exponentialSize_double (n₀ t : ℝ) {r : ℝ} (hr : 0 < r) :
    exponentialSize n₀ r (t + factorTwoTime r) = 2 * exponentialSize n₀ r t := by
  have h : r * factorTwoTime r = Real.log 2 := by
    rw [factorTwoTime, abs_of_pos hr, ← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']
  rw [exponentialSize, mul_add, h, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    exponentialSize]
  ring

/-- A declining clone halves over one factor-two time. -/
theorem exponentialSize_halve (n₀ t : ℝ) {r : ℝ} (hr : r < 0) :
    exponentialSize n₀ r (t + factorTwoTime r) = exponentialSize n₀ r t / 2 := by
  have h : r * factorTwoTime r = -Real.log 2 := by
    rw [factorTwoTime, abs_of_neg hr, div_neg, mul_neg, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hr.ne]
  rw [exponentialSize, mul_add, h, Real.exp_add, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), exponentialSize]
  ring

/-- Conventional residual-based OLS standard error of the log-size slope,
`sqrt (RSS / ((m - 2) * S_tt))`. It is unavailable with fewer than three visits, no time
variation, or a nonpositive size. This statistic is not a posterior interval. -/
noncomputable def logRateStdError {m : ℕ} (t n : Fin m → ℝ) : Option ℝ := by
  classical
  let y := fun i => Real.log (n i)
  exact if 2 < m ∧ 0 < sxy t t ∧ ∀ i, 0 < n i then
    some (Real.sqrt (rssLine t y (olsIntercept t y) (olsSlope t y) / (((m : ℝ) - 2) * sxy t t)))
  else none

/-- For each joint posterior draw of the fractions, a constant positive volume leaves the fitted
rate unchanged and scales the size back-extrapolated from a chosen visit `first` by that volume.
This identity holds on any time grid: `first` need not be the earliest visit, and the times may
coincide. To estimate clone size at treatment start under the constant-rate model, use at least
two distinct visit times to identify the OLS rate and choose the earliest visit as `first`.
The posterior `p` need not factor across visits; no frequentist coverage is asserted. -/
theorem posterior_rate_initialSize_volume {Ω : Type*} {m : ℕ} (p : PMF Ω) (t : Fin m → ℝ)
    (first : Fin m) {c : Ω → Fin m → ℝ} {A : Fin m → ℝ} {V : ℝ}
    (hc : ∀ ω i, 0 < c ω i) (hA : ∀ i, 0 < A i) (hV : 0 < V) :
    (p.map fun ω =>
      let n := fun i => cloneSize (c ω i) (A i) V
      let r := logLinearRate t n
      (r, backExtrapolatedSize (n first) r (t first))) =
      (p.map fun ω =>
        let n := fun i => c ω i * A i
        let r := logLinearRate t n
        (r, V * backExtrapolatedSize (n first) r (t first))) := by
  congr 1
  funext ω
  dsimp only
  rw [logLinearRate_volume_invariant t (hc ω) hA hV]
  congr 1
  unfold backExtrapolatedSize cloneSize
  ring

end Domains.Biology.CancerGenomics.ClonalGrowthRate
