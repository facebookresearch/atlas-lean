/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Renewal.Process
public import Mathlib.Data.Set.Card

import Mathlib.Order.Interval.Set.Nat
import MathlibExt.Probability.Distributions.ExponentialMoments

/-! # Renewal epochs and counts, including coincident arrivals -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MathlibExt.Probability.RenewalProcessesWanted

/-- **Renewal processes.**
Suppose the gaps are independent, identically distributed and nonnegative, with positive
probability of a positive gap. The epochs start at zero; their successive differences are the
gaps. The epochs are nondecreasing on every path and tend to infinity almost surely. On that
same event, for every $t\ge0$, the count $N(t)$ is the greatest index with epoch at most $t$
and is the number of such indices excluding the initial index. Coincident renewals count
separately, including at zero. For strictly positive gaps these are the renewals in $(0,t]$.

The extended mean gap $m$ is positive. The rate is $1/m$, with positive recurrence for finite
$m$ and null recurrence for infinite $m$, exactly the zero-rate case. Exponential gaps of rate
$r>0$ give mean $1/r$ and a Poisson counting process of rate $r$.

Sources:
- K. Sigman, *Some basic renewal theory: The Renewal Reward Theorem* (2018),
  [§1.1 and Remark 1, p. 1](https://www.columbia.edu/~ks20/4106-18-Fall/Notes-RRT.pdf#page=1),
  for nonnegative gaps, epochs, counts and recurrence. The count defaults to zero on an exceptional
  path with infinitely many arrivals by $t$; this convention is not part of the cited result.
- K. Sigman, *Notes on the Poisson Process* (2009),
  [§1.3, Definition 1.2, p. 3](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-PP.pdf#page=3),
  for the exponential-gap definition and mean, and
  [§1.6 and Proposition 1.3, pp. 9–10](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-PP.pdf#page=9)
  for stationary, independent Poisson increments. -/
theorem renewalProcess_specification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : RenewalProcess P) :
    (∀ ω, PoissonProcess.arrivalTime p.gap 0 ω = 0 ∧
      Monotone (fun n => PoissonProcess.arrivalTime p.gap n ω) ∧
      ∀ n, PoissonProcess.arrivalTime p.gap (n + 1) ω -
        PoissonProcess.arrivalTime p.gap n ω = p.gap n ω) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun n => PoissonProcess.arrivalTime p.gap n ω) atTop atTop ∧
      ∀ t : ℝ≥0,
        {n : ℕ | 1 ≤ n ∧ PoissonProcess.arrivalTime p.gap n ω ≤ t}.Finite ∧
        PoissonProcess.count p.gap t ω =
          {n : ℕ | 1 ≤ n ∧ PoissonProcess.arrivalTime p.gap n ω ≤ t}.ncard ∧
        (∀ n, PoissonProcess.arrivalTime p.gap n ω ≤ t ↔
          n ≤ PoissonProcess.count p.gap t ω) ∧
        ((∀ n, 0 < p.gap n ω) → PoissonProcess.count p.gap t ω =
          {n : ℕ | 1 ≤ n ∧ 0 < PoissonProcess.arrivalTime p.gap n ω ∧
            PoissonProcess.arrivalTime p.gap n ω ≤ t}.ncard)) ∧
    0 < p.meanGap ∧
    (0 ≤ p.rate ∧ ENNReal.ofReal p.rate = p.meanGap⁻¹) ∧
    (p.IsPositiveRecurrent ↔ 0 < p.meanGap ∧ p.meanGap < ⊤) ∧
    (p.IsNullRecurrent ↔ p.meanGap = ⊤) ∧
    (p.rate = 0 ↔ p.IsNullRecurrent) ∧
    (∀ r : ℝ≥0, 0 < r → HasLaw (p.gap 0) (expMeasure r) P →
      p.meanGap = ENNReal.ofReal (1 / (r : ℝ)) ∧ p.rate = (r : ℝ) ∧
      IsPoissonProcess (PoissonProcess.count p.gap) r P) := by
  have hm (ω) := PoissonProcess.arrivalTime_mono p.gap ω (p.gap_nonneg · ω)
  refine ⟨fun ω ↦ ⟨PoissonProcess.arrivalTime_zero _ _, hm ω, fun n ↦ ?_⟩, ?_,
    p.meanGap_pos, ?_, ?_, ?_, p.rate_eq_zero_iff, ?_⟩
  · rw [PoissonProcess.arrivalTime_succ, add_sub_cancel_left]
  · -- A single divergence event works for every observation time, even with tied epochs.
    filter_upwards [p.ae_tendsto_arrivalTime] with ω hdiv
    refine ⟨hdiv, fun t ↦ ?_⟩
    let S n := PoissonProcess.arrivalTime p.gap n ω
    obtain ⟨k, _, hk⟩ := hdiv.exists_le_lt_succ (a := 0) (x := (t : ℝ)) (by simp)
    have hc := PoissonProcess.count_of_gap p.gap t ω (p.gap_nonneg · ω) k hk
    have hcut (n : ℕ) : S n ≤ t ↔ n ≤ k := by
      constructor
      · intro h; by_contra! hn; exact hk.2.not_ge (((hm ω) hn).trans h)
      · intro h; exact ((hm ω) h).trans hk.1
    have he : {n : ℕ | 1 ≤ n ∧ S n ≤ t} = Icc 1 k := by
      ext n; exact and_congr_right fun _ ↦ hcut n
    change {n : ℕ | 1 ≤ n ∧ S n ≤ t}.Finite ∧ _
    have hcount : PoissonProcess.count p.gap t ω = {n : ℕ | 1 ≤ n ∧ S n ≤ t}.ncard := by
      simp [he, hc, ncard_Icc_nat]
    refine ⟨he ▸ finite_Icc .., hcount, fun n ↦ hc ▸ hcut n, fun hp ↦ hcount.trans ?_⟩
    congr 1; ext n; apply and_congr_right; intro hn
    have hpos := PoissonProcess.arrivalTime_strictMono hp (show 0 < n from hn)
    exact (and_iff_right (by simpa [S] using hpos : 0 < S n)).symm
  · rw [p.rate_eq_inv_toReal_meanGap, ← ENNReal.toReal_inv]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr p.meanGap_pos.ne')⟩
  · have law := hasLaw_map (p.measurable_gap 0).aemeasurable (P := P)
    have hmean := (p.meanGap_eq_of_hasLaw law).trans
      (law.lintegral_comp (f := fun x : ℝ ↦ ENNReal.ofReal x) (by fun_prop)).symm
    rw [p.isPositiveRecurrent_iff_integrable, and_iff_right p.meanGap_pos, hmean, lt_top_iff_ne_top]
    exact (lintegral_ofReal_ne_top_iff_integrable (p.measurable_gap 0).aestronglyMeasurable
      (ae_of_all P (p.gap_nonneg 0))).symm
  · rw [← p.rate_eq_zero_iff, p.rate_eq_inv_toReal_meanGap, inv_eq_zero,
      ENNReal.toReal_eq_zero_iff, or_iff_right p.meanGap_pos.ne']
  · intro r hr hlaw
    refine ⟨?_, p.rate_eq_and_isPoissonProcess_count hr hlaw⟩
    rw [p.meanGap_eq_of_integrable (hlaw.integrable_of_expMeasure hr),
      hlaw.integral_eq_inv_of_expMeasure hr, one_div]

end MathlibExt.Probability.RenewalProcessesWanted
