/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Basic
public import MathlibExt.Analysis.Convex.FirstOrderCondition
public import MathlibExt.Probability.Quantile

@[expose] public section

namespace MathlibExt.Economics.OptimalQuantileRetentionWanted

/-- **Set of quantile retentions.** Absolutely continuous `G` on `[0, 1]` with `G 0 = 0` and
`0 ≤ G' ≤ Q'` almost everywhere for Lebesgue measure restricted to `[0, 1]`. -/
noncomputable def retentionSet (Q : ℝ → ℝ) : Set (ℝ → ℝ) := {G |
  AbsolutelyContinuousOnInterval G 0 1 ∧ G 0 = 0 ∧
    ∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      0 ≤ deriv G z ∧ deriv G z ≤ deriv Q z}

/-- **Characterization of optimal quantile retentions under rank-dependent utility.**
Let the loss have law `μ`, a probability measure supported in `[0, M]` (`M > 0`) with
cdf strictly increasing on `[0, M]`. The source quantile `Q` is
`ProbabilityTheory.cdfQuantile μ` except at `t = 1`, where it is
`sInf {x | 1 ≤ ProbabilityTheory.cdf μ x}`, the right end of the support. In particular,
`Q 0 = 0`. Assume `Q` is absolutely continuous on `[0, 1]` (`hQac`).
Let `u : [0, ∞) → [0, ∞)` be strictly increasing and continuously differentiable on
`[0, ∞)` with derivative nonincreasing on `(0, ∞)`. Let `T : [0, 1] → [0, 1]` be
continuous, strictly increasing and onto, twice differentiable on `(0, 1)` and inverse-S
shaped: for some `b ∈ (0, 1)`, `T'` is strictly decreasing on `(0, b)` and strictly
increasing on `(b, 1)`. Assume `T'(0+) > 1` in the extended reals, allowing `+∞`
(expressed by `hT_right` as `T'` eventually exceeding some `c > 1` near `0+`, equivalent
given the shape monotonicity), and `T'(1-) = +∞` (`hT_blowup`).
Fix `Δ > 0`, `λ ≥ 0`, `W > M` and `Gtilde ∈ retentionSet Q` (`hGmem`).

The local Lagrangian is `U G = ∫₀¹ [u(W - G(z)) T'(z) + λ G(z)] dz - λ Δ`.
For every feasible retention `G ∈ retentionSet Q`, assume that its objective integrand
`z ↦ u(W - G(z)) T'(z) + λ G(z)` is interval integrable on `[0, 1]` (`hUint`).
The local adjoint is `N z = ∫_z¹ [λ - u'(W - Gtilde(t)) T'(t)] dt`.
For every `z ∈ [0, 1]`, assume that the adjoint integrand
`t ↦ λ - u'(W - Gtilde(t)) T'(t)` is interval integrable on `[z, 1]` (`hNint`).
These two explicit hypotheses express the source's tacit integral regularity.

Then `Gtilde` maximizes `U` over `retentionSet Q` if and only if, almost everywhere on
`[0, 1]`, `Gtilde'(z) = 0` where `N z < 0` and `Gtilde'(z) = Q'(z)` where `N z > 0`.
Where `N z = 0`, only the derivative bounds already supplied by `hGmem` are required.
The cdf monotonicity is restricted to `[0, M]`, as a compactly supported law cannot have
a globally strictly increasing cdf. This is the fixed-multiplier characterization for
the source's Lagrangian problem (13), with multiplier `λ` for `∫₀¹ G ≥ Δ` in its quantile
formulation (11) of optimal insurance under rank-dependent utility.

Source: Z. Q. Xu, X. Y. Zhou and S. C. Zhuang, "Optimal insurance under rank-dependent
utility and incentive compatibility", Mathematical Finance 29(2):659–692, 2019,
https://doi.org/10.1111/mafi.12185; accepted manuscript dated 21 January 2017,
Section 2 (Assumptions 2.1–2.3, problems (6), (10), (11) and (13), Lemma 2.2),
Section 3 (equations (14)–(16), Theorem 3.1) and the proof of Theorem 3.1 in the appendix. -/
theorem_wanted optimalQuantileRetention_characterization
    (M : ℝ) (hM : 0 < M)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (hSupp : μ ((Set.Icc (0 : ℝ) M)ᶜ) = 0)
    (hFstrict : StrictMonoOn (ProbabilityTheory.cdf μ) (Set.Icc (0 : ℝ) M)) :
    let Q : ℝ → ℝ := fun t =>
      if t = 1 then sInf {x : ℝ | 1 ≤ ProbabilityTheory.cdf μ x}
      else ProbabilityTheory.cdfQuantile μ t
    ∀ (hQac : AbsolutelyContinuousOnInterval Q (0 : ℝ) 1)
      (u : ℝ → ℝ)
      (hu_map : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ u x)
      (hu_strict : StrictMonoOn u (Set.Ici (0 : ℝ)))
      (hu_diff : ContDiffOn ℝ 1 u (Set.Ici (0 : ℝ)))
      (hu_conc : AntitoneOn (deriv u) (Set.Ioi (0 : ℝ)))
      (T : ℝ → ℝ)
      (hT_map : ∀ x ∈ Set.Icc (0 : ℝ) 1, T x ∈ Set.Icc (0 : ℝ) 1)
      (hT_cont : ContinuousOn T (Set.Icc (0 : ℝ) 1))
      (hT_strict : StrictMonoOn T (Set.Icc (0 : ℝ) 1))
      (hT_onto : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ Set.Icc (0 : ℝ) 1, T x = y)
      (hT_diff1 : DifferentiableOn ℝ T (Set.Ioo (0 : ℝ) 1))
      (hT_diff2 : DifferentiableOn ℝ (deriv T) (Set.Ioo (0 : ℝ) 1))
      (hT_shape : ∃ b ∈ Set.Ioo (0 : ℝ) 1,
        StrictAntiOn (deriv T) (Set.Ioo (0 : ℝ) b) ∧
        StrictMonoOn (deriv T) (Set.Ioo b 1))
      (hT_right : ∃ c : ℝ, 1 < c ∧
        ∀ᶠ z in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), c < deriv T z)
      (hT_blowup : Filter.Tendsto (deriv T)
        (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) Filter.atTop)
      (Δ : ℝ) (hΔ : 0 < Δ)
      (lam : ℝ) (hlam : 0 ≤ lam)
      (W : ℝ) (hW : M < W)
      (Gtilde : ℝ → ℝ)
      (hGmem : Gtilde ∈ retentionSet Q)
      (hUint : ∀ G ∈ retentionSet Q,
        IntervalIntegrable (fun z => u (W - G z) * deriv T z + lam * G z)
          MeasureTheory.volume 0 1)
      (hNint : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        IntervalIntegrable (fun t => lam - deriv u (W - Gtilde t) * deriv T t)
          MeasureTheory.volume z 1),
    let U : (ℝ → ℝ) → ℝ := fun G =>
      (∫ z in (0 : ℝ)..1, (u (W - G z) * deriv T z + lam * G z)) - lam * Δ
    let N : ℝ → ℝ := fun z =>
      ∫ t in z..1, (lam - deriv u (W - Gtilde t) * deriv T t)
    IsMaxOn U (retentionSet Q) Gtilde ↔
      ∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        (N z < 0 → deriv Gtilde z = 0) ∧
        (0 < N z → deriv Gtilde z = deriv Q z)

end MathlibExt.Economics.OptimalQuantileRetentionWanted
