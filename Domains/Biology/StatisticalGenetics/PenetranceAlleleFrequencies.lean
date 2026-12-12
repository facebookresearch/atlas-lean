/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.Statistics.BinomialLogContrast

/-!
# Penetrance from case and population carrier frequencies

`D` is disease by a fixed age and `A` is carriage in the same population. S1 is an
identity about events, whereas S2 substitutes frequencies from three samples. An
empirical ratio need not be in `[0, 1]`. S9 gives the first-order log interval; S10
shifts its center before exponentiation. In the paper's implementation the inputs to
S10 use the half-count adjustment and the reported endpoints are clipped to `[0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace StatisticalGenetics.Penetrance

/-- The plug-in penetrance `d * c / a` uses the prevalence `d`, the carrier frequency `c`
among cases, and the carrier frequency `a` in the population. Its statistical domain has
`a > 0`; the real expression returns zero at `a = 0`. There is no clipping.

Sources: McGurk et al., supplemental methods §4.2, Eq. S2,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
noncomputable def estimate (d c a : ℝ) : ℝ := d * c / a

/-- In a probability population `P`, for measurable disease and carriage events `D, A`
with `P A ≠ 0`, prevalence times case carrier frequency divided by population carrier
frequency equals the disease probability conditional on carriage, and lies in `[0, 1]`.
If there are no cases, the conditional case frequency is zero by convention.

Sources: McGurk et al., supplemental methods §§4.1–4.2, Eqs. S1–S2,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
theorem population_identity_and_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {D A : Set Ω}
    (hD : MeasurableSet D) (hA : MeasurableSet A) (ha : P A ≠ 0) :
    let π := estimate (P.real D) ((P[|D]).real A) (P.real A)
    π = (P[|A]).real D ∧ π ∈ Set.Icc (0 : ℝ) 1 := by
  haveI : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure ha
  have h := congrArg ENNReal.toReal (cond_eq_inv_mul_cond_mul hA hD P)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv] at h
  dsimp only
  have heq : estimate (P.real D) ((P[|D]).real A) (P.real A) = (P[|A]).real D := by
    unfold estimate Measure.real
    rw [h]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa using (measureReal_mono (μ := P[|A]) (Set.subset_univ D))

/-- Substituting observed counts `xD, xC, xA` and sample sizes `nD, nC, nA` gives
`(xD * xC * nA) / (xA * nD * nC)`. This algebraic equality also holds at zero counts
or sample sizes under totalized real division; such inputs need not define an estimate.

Sources: McGurk et al., supplemental methods §4.2, Eq. S2,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
theorem estimate_from_counts (xD nD xC nC xA nA : ℕ) :
    estimate (xD / (nD : ℝ)) (xC / (nC : ℝ)) (xA / (nA : ℝ)) =
      (xD : ℝ) * xC * nA / ((xA : ℝ) * nD * nC) := by
  simp only [estimate, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- For positive estimates `d, c, a`, the log penetrance estimate is
`log d + log c - log a`. This does not assert that observed binomial counts are nonzero.

Sources: McGurk et al., supplemental methods §4.6, Eq. S9,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
theorem log_estimate {d c a : ℝ} (hd : 0 < d) (hc : 0 < c) (ha : 0 < a) :
    Real.log (estimate d c a) = Real.log d + Real.log c - Real.log a := by
  rw [estimate, Real.log_div (mul_pos hd hc).ne' ha.ne', Real.log_mul hd.ne' hc.ne']

/-- For a positive candidate penetrance `π` and any real log center `m` and half-width `r`,
`π` lies between `exp (m - r)` and `exp (m + r)` exactly when `|m - log π| ≤ r`.
In S9, `m` is the log plug-in estimate and `r` is the normal critical value times the
square root of the three-term delta variance. S10 uses a bias-corrected `m` instead.

Sources: McGurk et al., supplemental methods §4.6, Eqs. S9–S10,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. The equivalence is derived here. -/
theorem mem_exp_interval_iff {π : ℝ} (hπ : 0 < π) (m r : ℝ) :
    π ∈ Set.Icc (Real.exp (m - r)) (Real.exp (m + r)) ↔ |m - Real.log π| ≤ r := by
  rw [Set.mem_Icc, ← Real.le_log_iff_exp_le hπ, ← Real.log_le_iff_le_exp hπ, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end StatisticalGenetics.Penetrance
